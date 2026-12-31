using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using UnityEditor;
using UnityEngine;
using VRC.Udon.Editor.ProgramSources;

namespace jp.ootr.TASM.Editor
{
    // UdonSharp names used here (UdonSharpBehaviour, UdonSharpProgramAsset and the naming of cross-behaviour externs) are those of the public MIT UdonSharp repository at revision aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c; see NOTICE.
    //
    // Keeps the U# surface of every compiled behaviour in a package of the project's own: a stub class per
    // `.tasm` (named like the program, see TASMStubGenerator) and an assembly definition so Unity compiles
    // them. Nothing is copied by hand; a stub that no program asks for any more is deleted. Why a package
    // under the project's `Packages` and not a folder of the importer package: the stubs have to be
    // committed with the project. A script that names a stub does not compile without it, and a compile error stops
    // Unity from loading this importer, so on a fresh clone with the folder missing nothing would ever generate it.
    // Why also not the importer package: a VPM install is not under version control and may be read-only.
    internal static class TASMStubWriter
    {
        private const string PackageName = "jp.ootr.tasm.generated";
        private const string GeneratedFolder = "Packages/" + PackageName;
        // A `Generated` folder inside the importer package would declare the same stubs a second time.
        private static string ImporterGeneratedFolder
        {
            get
            {
                var package = UnityEditor.PackageManager.PackageInfo.FindForAssembly(typeof(TASMStubWriter).Assembly);
                return package == null ? null : package.assetPath + "/Generated";
            }
        }
        private static readonly UTF8Encoding Utf8 = new UTF8Encoding(false);

        private static Dictionary<string, string> tasmByClass;
        // Whether a pass has finished since the reload. Why not the map: it is assigned before the files are written.
        private static bool synced;

        // The program the generated stub at `scriptPath` runs in place of, or null when the script is
        // not a generated stub. Only scripts in the generated folder qualify: a stub beside its program
        // finds it by path, and the same class name may live in two folders. The map is filled here when
        // the delayed sync has not run yet, since a build or Play Mode can start right after a reload.
        internal static string TasmPathOf(string scriptPath)
        {
            var folder = GeneratedFolder;
            var normalized = scriptPath.Replace('\\', '/');
            if (!normalized.StartsWith(folder + "/", StringComparison.Ordinal)) return null;
            var key = TASMStubPlan.KeyOfPath(normalized.Substring(folder.Length + 1));
            if (tasmByClass == null) Sync();
            string path;
            return tasmByClass != null && tasmByClass.TryGetValue(Path.GetFileNameWithoutExtension(key), out path) ? path : null;
        }

        [InitializeOnLoadMethod]
        private static void SyncAfterLoad() => EditorApplication.delayCall += () =>
        {
            // TasmPathOf may have run it already since the reload; a pass that failed is tried again.
            if (!synced) Sync();
        };

        internal static void Sync()
        {
            try { SyncStubs(); synced = true; }
            catch (Exception error) { Debug.LogError("[TASM] Cannot generate the U# stubs: " + error.Message); }
        }

        private static void SyncStubs()
        {
            var sources = new List<TASMStubPlan.Source>();
            foreach (var guid in AssetDatabase.FindAssetGUIDs("t:TASMProgramAsset"))
            {
                var path = AssetDatabase.GUIDToAssetPath(guid);
                var asset = AssetDatabase.LoadMainAssetAtPath(path) as TASMProgramAsset;
                if (asset == null) continue;
                // A namespaced program is `<Class>.<Namespace>.tasm`; a class name holds no dot.
                var className = Path.GetFileNameWithoutExtension(path);
                if (className.IndexOf('.') >= 0) className = className.Substring(0, className.IndexOf('.'));
                if (!string.IsNullOrEmpty(asset.CurrentAssemblyError))
                {
                    sources.Add(new TASMStubPlan.Source { TasmPath = path, ClassName = className, Invalid = true });
                    continue;
                }
                try
                {
                    var companion = Path.ChangeExtension(path, ".cs");
                    sources.Add(new TASMStubPlan.Source
                    {
                        TasmPath = path,
                        ClassName = className,
                        TypeId = asset.DeclaredTypeId(),
                        Derived = asset.IsDerived(),
                        SyncMode = asset.DeclaredSyncMode(),
                        Namespace = asset.DeclaredNamespace(),
                        HasCompanionStub = File.Exists(companion),
                        CompanionText = File.Exists(companion) ? File.ReadAllText(companion) : null,
                    });
                }
                catch (Exception error)
                {
                    Debug.LogError("[TASM] " + path + ": " + error.Message);
                    sources.Add(new TASMStubPlan.Source { TasmPath = path, ClassName = className, Invalid = true });
                }
            }
            // Nothing to generate and nothing generated before: write no package into a project without programs.
            tasmByClass = new Dictionary<string, string>(StringComparer.Ordinal);
            DeleteImporterGeneratedFolder();
            if (sources.Count == 0)
                if (!Directory.Exists(GeneratedFolder)) return;
            var existing = new Dictionary<string, string>(StringComparer.Ordinal);
            if (Directory.Exists(GeneratedFolder))
                foreach (var file in Directory.GetFiles(GeneratedFolder, "*.cs", SearchOption.AllDirectories))
                    existing[TASMStubPlan.KeyOfPath(file.Substring(GeneratedFolder.Length + 1).Replace('\\', '/'))] = File.ReadAllText(file);
            var plan = TASMStubPlan.Plan(sources, existing);
            foreach (var error in plan.Errors) Debug.LogError("[TASM] " + error);
            // Why no warning for installed packages: they bring dozens of methods that the project never calls from U#,
            // and whoever only installs one can do nothing about them.
            var installed = plan.LeftOut.Where(line => line.StartsWith("Packages/", StringComparison.Ordinal)).ToList();
            var own = plan.LeftOut.Except(installed).ToList();
            const string leftOut = "U# code cannot call the methods below, because U# cannot pass a type or use a name they have. The programs themselves run as compiled.\n";
            if (own.Count > 0) Debug.LogWarning("[TASM] " + leftOut + string.Join("\n", own));
            if (installed.Count > 0) Debug.Log("[TASM] Installed packages, nothing to do unless your own U# code needs them: " + leftOut + string.Join("\n", installed));
            tasmByClass = plan.TasmByClass;
            if (plan.Write.Count == 0 && plan.Delete.Count == 0)
            {
                // A stub that is already current, or a package left without stubs, still needs its assembly definition and notice.
                if (Directory.Exists(GeneratedFolder) && WriteAssemblyDefinition()) AssetDatabase.Refresh();
                EnsureProgramAssets(plan.TasmByClass.Keys);
                return;
            }
            Directory.CreateDirectory(GeneratedFolder);
            WriteAssemblyDefinition();
            // Deletes come first: on a case-insensitive file system a file of the old spelling is the file to be written.
            foreach (var file in plan.Delete)
            {
                var path = Path.Combine(GeneratedFolder, TASMStubPlan.PathOf(file));
                DeleteProgramAsset(Path.ChangeExtension(path, ".asset"), path + ".meta");
                File.Delete(path);
                if (File.Exists(path + ".meta")) File.Delete(path + ".meta");
                var folder = Path.GetDirectoryName(path);
                if (folder != GeneratedFolder && Directory.GetFileSystemEntries(folder).Length == 0)
                {
                    Directory.Delete(folder);
                    if (File.Exists(folder + ".meta")) File.Delete(folder + ".meta");
                }
            }
            // Why a refresh between the deletes and the writes of a case-only rename: the design assumes that otherwise
            // Unity keeps the old spelling in the assembly's source list (an assumption with no public record).
            if (plan.Delete.Any(file => plan.Write.Keys.Any(written => TASMStubPlan.Key(written) == TASMStubPlan.Key(file))))
                AssetDatabase.Refresh();
            foreach (var entry in plan.Write)
            {
                var path = Path.Combine(GeneratedFolder, TASMStubPlan.PathOf(entry.Key));
                Directory.CreateDirectory(Path.GetDirectoryName(path));
                File.WriteAllText(path, entry.Value, Utf8);
                WriteMeta(path);
            }
            AssetDatabase.Refresh();
            EnsureProgramAssets(plan.TasmByClass.Keys);
        }

        private const string ProgramAssetType = "UdonSharp.UdonSharpProgramAsset";

        // Only an asset that refers to this stub's script is ours; a file that merely has the name is left alone.
        // The stub's meta file is read before the stub goes, and only a text-serialized asset can be recognised.
        private static void DeleteProgramAsset(string path, string stubMeta)
        {
            if (!File.Exists(path) || !File.Exists(stubMeta)) return;
            var guid = File.ReadAllLines(stubMeta).FirstOrDefault(line => line.StartsWith("guid: ", StringComparison.Ordinal));
            if (guid == null) return;
            var text = File.ReadAllText(path);
            if (!text.Contains("sourceCsScript:") || !text.Contains(guid.Trim())) return;
            File.Delete(path);
            if (File.Exists(path + ".meta")) File.Delete(path + ".meta");
        }

        // An UdonSharp program asset is what lets the author put a stub on an object, and the design assumes that
        // UdonSharp does not create one for a script it did not see being made (no public record). Each stub gets
        // `<Class>.asset` beside it, with a guid derived from the file name like the stub's own so a scene that
        // refers to it survives the folder being regenerated. The type is found by name, as in TASMStubSwap, so a
        // project without UdonSharp is unaffected. A stub that already has a program asset is not given a second one.
        private static void EnsureProgramAssets(IEnumerable<string> classNames)
        {
            var type = AppDomain.CurrentDomain.GetAssemblies().Select(assembly => assembly.GetType(ProgramAssetType, false)).FirstOrDefault(found => found != null);
            if (type == null) return;
            var held = new Dictionary<MonoScript, string>();
            foreach (var guid in AssetDatabase.FindAssetGUIDs("t:UdonProgramAsset"))
            {
                var path = AssetDatabase.GUIDToAssetPath(guid);
                var asset = AssetDatabase.LoadMainAssetAtPath(path);
                if (asset == null || asset.GetType() != type) continue;
                var script = new SerializedObject(asset).FindProperty("sourceCsScript")?.objectReferenceValue as MonoScript;
                if (script != null && !held.ContainsKey(script)) held[script] = path;
            }
            var created = false;
            foreach (var className in classNames)
            {
                var stubPath = GeneratedFolder + "/" + TASMStubPlan.PathOf(className + ".cs");
                if (!File.Exists(stubPath)) continue;
                var script = AssetDatabase.LoadAssetAtPath<MonoScript>(stubPath);
                if (script == null) continue;
                var assetPath = GeneratedFolder + "/" + TASMStubPlan.PathOf(className + ".asset");
                if (held.ContainsKey(script) || File.Exists(assetPath)) continue;
                try
                {
                    var program = ScriptableObject.CreateInstance(type);
                    try
                    {
                        var programScript = MonoScript.FromScriptableObject(program);
                        var scriptGuid = AssetDatabase.AssetPathToGUID(AssetDatabase.GetAssetPath(programScript));
                        // Why not AssetDatabase.CreateAsset: it picks a random guid, and the stub's own guid is derived from its name so scenes keep their reference.
                        WriteIfDifferent(assetPath,
                            "%YAML 1.1\n%TAG !u! tag:unity3d.com,2011:\n--- !u!114 &11400000\nMonoBehaviour:\n  m_ObjectHideFlags: 0\n  m_CorrespondingSourceObject: {fileID: 0}\n  m_PrefabInstance: {fileID: 0}\n  m_PrefabAsset: {fileID: 0}\n  m_GameObject: {fileID: 0}\n  m_Enabled: 1\n  m_EditorHideFlags: 0\n"
                            + "  m_Script: {fileID: 11500000, guid: " + scriptGuid + ", type: 3}\n  m_Name: " + className + "\n  m_EditorClassIdentifier: \n"
                            + "  sourceCsScript: {fileID: 11500000, guid: " + GuidOf(stubPath) + ", type: 3}\n");
                    }
                    finally { UnityEngine.Object.DestroyImmediate(program); }
                    WriteMeta(assetPath);
                    created = true;
                }
                catch (Exception error)
                {
                    Debug.LogError("[TASM] Cannot create the program asset of " + className + ": " + error.Message);
                }
            }
            if (!created) return;
            AssetDatabase.Refresh();
            // UdonSharp fills in the new asset's program after it imports; the swap then stores the TASM program over it.
            TASMStubSwap.StartPolling();
        }

        // The text of the .meta files and of the .UdonSharp.asset below follows the files of the same kind in the MIT
        // UdonSharp repository at revision aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c (credited in unity/NOTICE).
        // The meta file is written before Unity imports the stub, with an identity derived from the file
        // name ignoring case (a case-only rename keeps its script): scenes and prefabs reference a stub by guid, and the folder is not under version control,
        // so a random guid would break them on a fresh clone or when a stub is deleted and recreated.
        private static void WriteMeta(string path)
        {
            var meta = path + ".meta";
            if (File.Exists(meta)) return;
            var guid = GuidOf(path);
            var importer = path.EndsWith(".asmdef", StringComparison.Ordinal) ? "AssemblyDefinitionImporter:\n  externalObjects: {}\n  userData: \n  assetBundleName: \n  assetBundleVariant: \n"
                : path.EndsWith(".asset", StringComparison.Ordinal) ? "NativeFormatImporter:\n  externalObjects: {}\n  mainObjectFileID: 11400000\n  userData: \n  assetBundleName: \n  assetBundleVariant: \n"
                : "MonoImporter:\n  externalObjects: {}\n  serializedVersion: 2\n  defaultReferences: []\n  executionOrder: 0\n  icon: {instanceID: 0}\n  userData: \n  assetBundleName: \n  assetBundleVariant: \n";
            File.WriteAllText(meta, "fileFormatVersion: 2\nguid: " + guid + "\n" + importer, Utf8);
        }

        // The identity follows the plan key (`<Class>[.<Namespace>].cs`), not the folder layout, so one class name in two namespaces gets two identities.
        private static string GuidOf(string path)
        {
            var relative = path.Replace('\\', '/');
            relative = relative.StartsWith(GeneratedFolder + "/", StringComparison.Ordinal) ? relative.Substring(GeneratedFolder.Length + 1) : Path.GetFileName(relative);
            using (var md5 = System.Security.Cryptography.MD5.Create())
                return BitConverter.ToString(md5.ComputeHash(Encoding.UTF8.GetBytes("typeudon-stub:" + TASMStubPlan.Key(TASMStubPlan.KeyOfPath(relative))))).Replace("-", "").ToLowerInvariant();
        }

        private const string AssemblyName = "jp.ootr.TASM.Generated";
        private const string UdonSharpAssemblyScript = "UdonSharpAssemblyDefinition";
        // The fixed local identity of an assembly definition's main object, which an object reference to it names.
        // The fileID of the UdonSharp assembly definition asset, public in the MIT UdonSharp repository at aecbdbb
        // (Runtime/Libraries/UdonSharp.Lib.asset:15).
        private const long AsmdefFileId = 5897886265953266890;

        // UdonSharp only compiles a script that belongs to a "U# assembly definition", an asset beside the
        // asmdef that refers to it, and without one it rejects every stub ("does not belong to a U# assembly").
        // It is written as text with the identities known beforehand because the asmdef is not imported yet when
        // this runs, and the asset has to be there when the asmdef is first compiled. A project without UdonSharp has no such script and gets none. The script is found by asset name because looking up its type by name found nothing in Unity 6000.0.67f1 with SDK 3.11.0-beta.1, so no asset was written.
        private static bool WriteUdonSharpAssembly()
        {
            var scripts = AssetDatabase.FindAssets(UdonSharpAssemblyScript + " t:MonoScript")
                .Where(guid => Path.GetFileNameWithoutExtension(AssetDatabase.GUIDToAssetPath(guid)) == UdonSharpAssemblyScript).ToList();
            // Several scripts of that name leave no way to tell which one is UdonSharp's, and pointing the asset at the wrong one is worse than writing none.
            if (scripts.Count != 1) return false;
            var scriptGuid = scripts[0];
            var path = GeneratedFolder + "/" + AssemblyName + ".UdonSharp.asset";
            var changed = WriteIfDifferent(path,
                "%YAML 1.1\n%TAG !u! tag:unity3d.com,2011:\n--- !u!114 &11400000\nMonoBehaviour:\n  m_ObjectHideFlags: 0\n  m_CorrespondingSourceObject: {fileID: 0}\n  m_PrefabInstance: {fileID: 0}\n  m_PrefabAsset: {fileID: 0}\n  m_GameObject: {fileID: 0}\n  m_Enabled: 1\n  m_EditorHideFlags: 0\n"
                + "  m_Script: {fileID: 11500000, guid: " + scriptGuid + ", type: 3}\n  m_Name: " + AssemblyName + ".UdonSharp\n  m_EditorClassIdentifier: \n"
                + "  sourceAssembly: {fileID: " + AsmdefFileId + ", guid: " + GuidOf(GeneratedFolder + "/" + AssemblyName + ".asmdef") + ", type: 3}\n");
            WriteMeta(path);
            return changed;
        }

        private static bool WriteAssemblyDefinition()
        {
            var changed = WriteIfDifferent(GeneratedFolder + "/jp.ootr.TASM.Generated.asmdef",
                "{\n  \"name\": \"jp.ootr.TASM.Generated\",\n  \"references\": [\"UdonSharp.Runtime\", \"VRC.Udon\"],\n  \"overrideReferences\": true,\n  \"precompiledReferences\": [\"VRCSDKBase.dll\"],\n  \"autoReferenced\": true\n}\n");
            WriteMeta(GeneratedFolder + "/jp.ootr.TASM.Generated.asmdef");
            changed |= WriteUdonSharpAssembly();
            // A package folder under `Packages` is only a package once it has this file; Unity notices it on resolving.
            if (WriteIfDifferent(GeneratedFolder + "/package.json",
                "{\n  \"name\": \"" + PackageName + "\",\n  \"displayName\": \"TASM generated stubs\",\n  \"version\": \"1.0.0\",\n  \"unity\": \"6000.0\",\n  \"description\": \"U# stubs the TASM importer generates from the .tasm programs of this project. Commit this folder: scripts that name a stub need it to compile.\"\n}\n"))
            {
                changed = true;
                UnityEditor.PackageManager.Client.Resolve();
            }
            changed |= WriteIfDifferent(GeneratedFolder + "/NOTICE.txt", GeneratedNotice);
            return changed;
        }

        // Why written: the layout of the generated files is adapted from the MIT UdonSharp repository, and the generated
        // folder is committed with the user's project, so its MIT notice has to travel with the files.
        private const string GeneratedNotice =
            "The layout of the .UdonSharp.asset, the program assets and the .meta files in this folder is adapted from the MIT-licensed UdonSharp project (https://github.com/vrchat-community/UdonSharp, revision aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c). Keep this notice with these files.\n\n"
            + "MIT License\n\nCopyright (c) 2020-2021 Merlin and UdonSharp Contributors\nCopyright (c) 2022-Present VRChat Inc.\n\nPermission is hereby granted, free of charge, to any person obtaining a copy\nof this software and associated documentation files (the \"Software\"), to deal\nin the Software without restriction, including without limitation the rights\nto use, copy, modify, merge, publish, distribute, sublicense, and/or sell\ncopies of the Software, and to permit persons to whom the Software is\nfurnished to do so, subject to the following conditions:\n\nThe above copyright notice and this permission notice shall be included in all\ncopies or substantial portions of the Software.\n\nTHE SOFTWARE IS PROVIDED \"AS IS\", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR\nIMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,\nFITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE\nAUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER\nLIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,\nOUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE\nSOFTWARE.\n";

        // Deleted so one stub does not exist twice under one guid.
        private static void DeleteImporterGeneratedFolder()
        {
            var folder = ImporterGeneratedFolder;
            if (folder == null || !Directory.Exists(folder)) return;
            try
            {
                Directory.Delete(folder, true);
                if (File.Exists(folder + ".meta")) File.Delete(folder + ".meta");
            }
            catch (Exception error) { Debug.LogError("[TASM] Cannot remove the duplicate stub folder " + folder + ": " + error.Message); }
        }

        private static bool WriteIfDifferent(string path, string text)
        {
            if (File.Exists(path) && File.ReadAllText(path) == text) return false;
            File.WriteAllText(path, text, Utf8);
            return true;
        }

        private sealed class AfterImport : AssetPostprocessor
        {
            private static void OnPostprocessAllAssets(string[] imported, string[] deleted, string[] moved, string[] movedFrom)
            {
                foreach (var list in new[] { imported, deleted, moved, movedFrom })
                    foreach (var path in list)
                        if (path.EndsWith(".tasm", StringComparison.Ordinal))
                        {
                            EditorApplication.delayCall += Sync;
                            return;
                        }
            }
        }
    }
}
