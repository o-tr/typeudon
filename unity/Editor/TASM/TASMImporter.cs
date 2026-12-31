using System;
using System.IO;
using UnityEngine;

namespace jp.ootr.TASM.Editor
{
    // Why written: the assembled program depends on the SDK's assembler and the loaded assemblies, so a changed SDK
    // package version has to reimport every .tasm; Unity has no other way to see that the importer's inputs moved.
    [UnityEditor.InitializeOnLoad]
    internal static class TASMSdkDependency
    {
        internal const string Name = "tasm-sdk-version";

        static TASMSdkDependency()
        {
            var package = UnityEditor.PackageManager.PackageInfo.FindForAssembly(typeof(VRC.Udon.ProgramSources.SerializedUdonProgramAsset).Assembly);
            UnityEditor.AssetDatabase.RegisterCustomDependency(Name, UnityEngine.Hash128.Compute(package == null ? "unknown" : package.name + "@" + package.version));
        }
    }

    [UnityEditor.AssetImporters.ScriptedImporter(11, "tasm")]
    public class TASMImporter : UnityEditor.AssetImporters.ScriptedImporter
    {
        public override void OnImportAsset(UnityEditor.AssetImporters.AssetImportContext ctx)
        {
            ctx.DependsOnCustomDependency(TASMSdkDependency.Name);
            var root = ScriptableObject.CreateInstance<TASMProgramAsset>();
            var serialized = ScriptableObject.CreateInstance<VRC.Udon.ProgramSources.SerializedUdonProgramAsset>();
            ctx.AddObjectToAsset("Imported Type Assembly Program", root);
            ctx.AddObjectToAsset("Serialized Udon Program", serialized);
            ctx.SetMainObject(root);
            System.Collections.Generic.List<TASMDocument.Section> sections;
            string hash;
            try
            {
                if (new FileInfo(ctx.assetPath).Length > (long)TASMDocument.MaximumCharacters * 4)
                    throw new FormatException("TASM file exceeds size limit.");
                using (var stream = File.OpenRead(ctx.assetPath))
                using (var sha = System.Security.Cryptography.SHA256.Create())
                {
                    hash = BitConverter.ToString(sha.ComputeHash(stream)).Replace("-", "").ToLowerInvariant();
                    stream.Position = 0;
                    using (var reader = new StreamReader(stream))
                        sections = TASMDocument.ParseBundle(reader.ReadToEnd());
                }
            }
            catch (Exception error)
            {
                root.RejectSource(error.Message, serialized);
                ctx.LogImportError(error.Message, root);
                return;
            }

            foreach (var section in sections)
            {
                var asset = root;
                var program = serialized;
                if (section.Name.Length != 0)
                {
                    asset = ScriptableObject.CreateInstance<TASMProgramAsset>();
                    asset.name = section.Name;
                    program = ScriptableObject.CreateInstance<VRC.Udon.ProgramSources.SerializedUdonProgramAsset>();
                    // Identifiers are independent of section order, so reimport preserves references.
                    ctx.AddObjectToAsset("Child Program " + section.Name, asset);
                    ctx.AddObjectToAsset("Child Serialized Program " + section.Name, program);
                }
                asset.SetSource(section.Source, program, section.Name, section.Document, hash);
                asset.RefreshProgram();
                asset.AssembleIfSkipped();
                if (!string.IsNullOrEmpty(asset.CurrentAssemblyError))
                {
                    ctx.LogImportError(asset.CurrentAssemblyError, asset);
                    if (asset != root)
                        root.RejectSource("Invalid embedded @SubBehaviour program " + section.Name + ": " + asset.CurrentAssemblyError, serialized);
                }
            }
        }
    }
}
