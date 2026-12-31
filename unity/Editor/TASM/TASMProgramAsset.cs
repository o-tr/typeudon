using System;
using UnityEditor;
using UnityEngine;
using VRC.Udon;
using VRC.Udon.Editor;
using VRC.Udon.Editor.ProgramSources;

namespace jp.ootr.TASM.Editor
{
    // The base-class members this class uses (RefreshProgramImpl and the program, serializedUdonProgramAsset and
    // udonAssembly fields) are the ones UdonSharp's
    // UdonSharpProgramAsset also uses, see UdonSharp (MIT) revision aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c,
    // Packages/com.vrchat.UdonSharp/Editor/UdonSharpProgramAsset.cs.
    public class TASMProgramAsset : UdonAssemblyProgramAsset
    {
        [NonSerialized] private jp.ootr.TASM.Editor.TASMDocument document;
        [NonSerialized] private string documentSource;
        // Why not the base class's assemblyError: reading and writing it has no public source, so the importer keeps
        // its own error text, which its inspector and the importer report.
        [SerializeField] private string importError;
        [SerializeField] private string programName;
        [SerializeField] private string importedSourceHash;
        // What the document declares about the component and its stub. They are stored at import because the stub
        // writer reads them for every program after each script reload, which would otherwise parse every file again.
        [SerializeField] private string declaredTypeId;
        [SerializeField] private string declaredNamespace;
        [SerializeField] private string declaredSyncMode;
        [SerializeField] private bool derived;
        internal string ProgramName => programName ?? "";

        private string ErrorText
        {
            get => importError;
            set => importError = value;
        }

        // Return the importer's own serialized sub-asset to avoid creating assets during import and
        // to keep the imported program current. UdonSharp reads this property in its public source;
        // the override was checked by compilation through public APIs, not by inspecting SDK internals.
        // Return null if the import errored.
        public override VRC.Udon.AbstractSerializedUdonProgramAsset SerializedProgramAsset => string.IsNullOrEmpty(ErrorText) ? serializedUdonProgramAsset : null;

        internal void SetSource(string source, VRC.Udon.AbstractSerializedUdonProgramAsset serialized,
            string name = "", TASMDocument parsed = null, string hash = null)
        {
            udonAssembly = source;
            programName = name;
            importedSourceHash = hash;
            document = parsed;
            documentSource = parsed == null ? null : source;
            declaredTypeId = parsed?.TypeId;
            declaredNamespace = parsed?.BehaviourNamespace;
            declaredSyncMode = parsed?.BehaviourSyncMode;
            derived = parsed?.Specializes != null;
            serializedUdonProgramAsset = serialized;
        }

        internal void RejectSource(string error, VRC.Udon.AbstractSerializedUdonProgramAsset serialized)
        {
            SetSource("", serialized);
            program = null;
            ErrorText = error;
        }


        // A fresh program of this source with one more %SystemInt64 variable, not exported. The stored program
        // cannot be given a variable afterwards, so the assembly is assembled again with the declaration.
        internal VRC.Udon.Common.Interfaces.IUdonProgram AssembleWithLongVariable(string symbol, long value)
        {
            var parsed = ParsedDocument();
            var added = UdonProgramAssembler.Assemble(UdonProgramAssembler.WithData(parsed.Assembly, symbol + ": %SystemInt64, null"));
            parsed.Apply(added);
            added.Heap.SetHeapVariable(added.SymbolTable.GetAddressFromSymbol(symbol), value, typeof(long));
            return added;
        }

        // Why not rely on RefreshProgram alone: the design assumes that a file imported in Play Mode, new or
        // changed, can be left with a serialized program that retrieves null until it is imported again in Edit Mode.
        // This is an assumption of the design, with no public record, and the call below is harmless if it is wrong.
        internal void AssembleIfSkipped()
        {
            if (program != null || !string.IsNullOrEmpty(ErrorText)) return;
            RefreshProgramImpl();
            if (program != null) serializedUdonProgramAsset.StoreProgram(program);
        }

        internal jp.ootr.TASM.Editor.TASMDocument ParsedChildren() => ParsedDocument();

        // The strings an Inspector may store in each string-union field, by field name.
        internal System.Collections.Generic.IReadOnlyDictionary<string, System.Collections.Generic.HashSet<string>> StringChoices()
            => ParsedDocument().Choices;

        // The sync mode the program declares for its component, or null when it names none.
        internal string DeclaredSyncMode() => Declared(declaredSyncMode);

        // The C# namespace the program declares for its generated stub, or null when it names none.
        internal string DeclaredNamespace() => Declared(declaredNamespace);

        internal bool IsDerived()
        {
            RequireValid();
            return derived;
        }

        internal string DeclaredTypeId() => Declared(declaredTypeId);

        // Unity stores a null string as an empty one.
        private string Declared(string value)
        {
            RequireValid();
            return string.IsNullOrEmpty(value) ? null : value;
        }

        // Each section authenticates the complete bundle from which it was imported.
        internal string ImportedSourceSha256() => importedSourceHash;

        internal static VRC.SDKBase.Networking.SyncType ToSyncType(string mode)
        {
            switch (mode)
            {
                case "None": return VRC.SDKBase.Networking.SyncType.None;
                case "Continuous": return VRC.SDKBase.Networking.SyncType.Continuous;
                case "Manual": return VRC.SDKBase.Networking.SyncType.Manual;
                default: throw new ArgumentException("Unknown sync mode " + mode);
            }
        }

        private jp.ootr.TASM.Editor.TASMDocument ParsedDocument()
        {
            RequireValid();
            if (document == null || !ReferenceEquals(documentSource, udonAssembly))
            {
                document = jp.ootr.TASM.Editor.TASMDocument.Parse(udonAssembly);
                documentSource = udonAssembly;
            }
            return document;
        }

        private void RequireValid()
        {
            if (!string.IsNullOrEmpty(ErrorText))
                throw new InvalidOperationException("TASM program is invalid: " + ErrorText);
        }

        protected override void RefreshProgramImpl()
        {
            if (string.IsNullOrEmpty(udonAssembly))
            {
                program = null;
                if (string.IsNullOrEmpty(ErrorText)) ErrorText = "Assembly source is empty.";
                return;
            }

            try
            {
                if (document == null || !ReferenceEquals(documentSource, udonAssembly))
                {
                    document = jp.ootr.TASM.Editor.TASMDocument.Parse(udonAssembly);
                    documentSource = udonAssembly;
                }
                program = UdonProgramAssembler.Assemble(document.Assembly);
                document.Apply(program);
                ErrorText = null;
            }
            catch (Exception e)
            {
                document = null;
                documentSource = null;
                program = null;
                // Why not logged here: the importer reports the error once through the import context.
                ErrorText = e.Message;
            }
        }

        internal string CurrentAssemblyError => ErrorText;
    }

    [CustomEditor(typeof(TASMProgramAsset))]
    internal class TASMProgramAssetEditor : UnityEditor.Editor
    {
        public override void OnInspectorGUI()
        {
            serializedObject.Update();

            using (new EditorGUI.DisabledScope(true))
            {
                EditorGUILayout.ObjectField("Script",
                    MonoScript.FromScriptableObject((TASMProgramAsset)target),
                    typeof(MonoScript), false);
            }

            var importError = ((TASMProgramAsset)target).CurrentAssemblyError;
            if (!string.IsNullOrEmpty(importError))
                EditorGUILayout.HelpBox(importError, MessageType.Error);
        }
    }
}
