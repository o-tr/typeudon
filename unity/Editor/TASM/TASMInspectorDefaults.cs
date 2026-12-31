using System;
using System.Collections;
using System.Collections.Generic;
using UnityEditor;
using UnityEditor.Build;
using UnityEditor.Build.Reporting;
using UnityEngine;
using UnityEngine.SceneManagement;
using VRC.Udon;
using VRC.Udon.Common;

namespace jp.ootr.TASM.Editor
{
    // The default Udon Inspector stores the type's default (0, false, null) for every listed variable that has no
    // stored value (observed), which would replace the field initializers
    // of a TASM program. The initial values are stored first, when the object's Inspector header is drawn.
    // A stored value replaces the program's, so the compiler's own variables (reserved __ names, the type id among
    // them) are not left at what an earlier program held: they follow the current program here and, for scene objects,
    // before a run. The build validator refuses a stale one in a prefab asset.
    // Why not a custom Inspector: it would have to replace the SDK's UdonBehaviour editor, sync settings included.
    internal static class TASMInspectorDefaults
    {
        private struct Seen
        {
            internal UnityEngine.Object Source;
            internal HashSet<string> Symbols;
        }

        // What each component held when its header was last drawn. Picking a program in the Inspector stores the
        // type defaults before the header is drawn again, so those are told apart by not having been there.
        private static readonly Dictionary<int, Seen> LastSeen = new Dictionary<int, Seen>();

        // Before TASMInspectorBuildValidator, which refuses a stored value of another type.
        private sealed class BeforeValidation : IProcessSceneWithReport
        {
            public int callbackOrder => int.MaxValue - 1;

            public void OnProcessScene(Scene scene, BuildReport report) => RefreshInternal(scene);
        }

        internal static void RefreshInternal(Scene scene)
        {
            if (!scene.IsValid() || !scene.isLoaded) return;
            foreach (var root in scene.GetRootGameObjects())
                foreach (var behaviour in root.GetComponentsInChildren<UdonBehaviour>(true))
                    Fill(behaviour, false, null);
        }

        internal struct Default
        {
            internal string Symbol;
            internal Type Type;
            internal object Value;
        }

        // Keyed by the imported source, so a reimported program is read again.
        private static readonly Dictionary<string, List<Default>> Cache = new Dictionary<string, List<Default>>(StringComparer.Ordinal);

        // The variable table is typed per element, and the element type is known only from the program.
        private abstract class Adder
        {
            internal abstract bool Add(UdonBehaviour behaviour, string symbol, object value);
        }

        private sealed class Adder<T> : Adder
        {
            internal override bool Add(UdonBehaviour behaviour, string symbol, object value)
            {
                // Each component gets its own copy of an array, so editing one does not change another's.
                if (value is Array array) value = array.Clone();
                return behaviour.publicVariables.TryAddVariable(new UdonVariable<T>(symbol, value == null ? default : (T)value));
            }
        }

        // Stores `value` under `symbol` as a variable of `type`; false when the table already holds the symbol.
        internal static bool Store(UdonBehaviour behaviour, string symbol, Type type, object value) =>
            ((Adder)Activator.CreateInstance(typeof(Adder<>).MakeGenericType(type))).Add(behaviour, symbol, value);

        [InitializeOnLoadMethod]
        private static void Register() => UnityEditor.Editor.finishedDefaultHeaderGUI += OnHeader;

        private static void OnHeader(UnityEditor.Editor editor)
        {
            if (EditorApplication.isPlayingOrWillChangePlaymode) return;
            foreach (var target in editor.targets)
                if (target is GameObject gameObject)
                    foreach (var behaviour in gameObject.GetComponents<UdonBehaviour>())
                        Draw(behaviour);
                else if (target is UdonBehaviour behaviour)
                    Draw(behaviour);
        }

        private static void Draw(UdonBehaviour behaviour)
        {
            var id = behaviour.GetInstanceID();
            var before = LastSeen.TryGetValue(id, out var last) && last.Source != behaviour.programSource ? last.Symbols : null;
            Fill(behaviour, true, before);
            var symbols = new HashSet<string>(StringComparer.Ordinal);
            if (behaviour.publicVariables != null) symbols.UnionWith(behaviour.publicVariables.VariableSymbols);
            LastSeen[id] = new Seen { Source = behaviour.programSource, Symbols = symbols };
        }

        // `before` is set when the program source changed: the symbols the component held under the old one.
        private static void Fill(UdonBehaviour behaviour, bool addMissing, HashSet<string> before)
        {
            if (!(behaviour.programSource is TASMProgramAsset asset) || !string.IsNullOrEmpty(asset.CurrentAssemblyError)
                || behaviour.publicVariables == null) return;
            var defaults = DefaultsOf(asset);
            // The Inspector stores nothing but type defaults, so one other new value means the values came with the
            // program source (pasted, or set by a script) and are all kept.
            if (before != null)
                foreach (var entry in defaults)
                    if (!IsInternal(entry.Symbol) && !before.Contains(entry.Symbol)
                        && behaviour.publicVariables.TryGetVariableValue(entry.Symbol, out object arrived) && !IsTypeDefault(arrived))
                    {
                        before = null;
                        break;
                    }
            var changed = false;
            foreach (var entry in defaults)
            {
                if (behaviour.publicVariables.TryGetVariableValue(entry.Symbol, out object stored))
                {
                    // Serialized field names cannot start with __, so such a value was never the user's.
                    var replaceable = IsInternal(entry.Symbol)
                        || (before != null && !before.Contains(entry.Symbol) && IsTypeDefault(stored));
                    if (!replaceable || StructuralComparisons.StructuralEqualityComparer.Equals(stored, entry.Value)) continue;
                    behaviour.publicVariables.RemoveVariable(entry.Symbol);
                    changed = true;
                }
                else if (!addMissing) continue;
                changed |= Store(behaviour, entry.Symbol, entry.Type, entry.Value);
            }
            if (!changed) return;
            EditorUtility.SetDirty(behaviour);
            if (PrefabUtility.IsPartOfPrefabInstance(behaviour)) PrefabUtility.RecordPrefabInstancePropertyModifications(behaviour);
        }

        internal static bool IsInternal(string symbol) => symbol.StartsWith("__", StringComparison.Ordinal);

        // A compiler variable whose stored value is not the current program's, or null.
        internal static string StaleInternal(UdonBehaviour behaviour, TASMProgramAsset asset)
        {
            if (behaviour.publicVariables == null) return null;
            foreach (var entry in DefaultsOf(asset))
                if (IsInternal(entry.Symbol) && behaviour.publicVariables.TryGetVariableValue(entry.Symbol, out object stored)
                    && !StructuralComparisons.StructuralEqualityComparer.Equals(stored, entry.Value))
                    return entry.Symbol;
            return null;
        }

        internal static bool IsTypeDefault(object value) =>
            value == null || (value.GetType().IsValueType && value.Equals(Activator.CreateInstance(value.GetType())));

        internal static List<Default> DefaultsOf(TASMProgramAsset asset)
        {
            var key = asset.ImportedSourceSha256() + "/" + asset.ProgramName;
            if (Cache.TryGetValue(key, out var defaults)) return defaults;
            defaults = new List<Default>();
            var program = asset.SerializedProgramAsset.RetrieveProgram();
            if (program == null) return defaults;
            var document = asset.ParsedChildren();
            var declared = UdonProgramAssembler.DeclaredTypes(document.Assembly);
            // The variables the importer wires itself stay absent until it has an object to put there.
            var wired = new HashSet<string>(StringComparer.Ordinal) { TASMDocument.CreatedChildrenRecord };
            if (document.Owner != null) wired.Add(document.Owner);
            foreach (var child in document.Children) wired.Add(child.Field);
            foreach (var symbol in program.SymbolTable.GetExportedSymbols())
            {
                if (wired.Contains(symbol) || !declared.TryGetValue(symbol, out var name)) continue;
                var type = UdonProgramAssembler.TypeNamed(name);
                var value = program.Heap.GetHeapVariable(program.SymbolTable.GetAddressFromSymbol(symbol));
                if (type == null || (value != null && !type.IsInstanceOfType(value))) continue;
                defaults.Add(new Default { Symbol = symbol, Type = type, Value = value });
            }
            Cache[key] = defaults;
            return defaults;
        }
    }
}
