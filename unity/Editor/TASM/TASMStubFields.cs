using System;
using System.Collections.Generic;
using UnityEditor;
using UnityEditor.Build;
using UnityEditor.Build.Reporting;
using UnityEditor.SceneManagement;
using UnityEngine;
using UnityEngine.SceneManagement;
using VRC.Udon;

namespace jp.ootr.TASM.Editor
{
    // The serialized fields of a component placed through a stub. The stub declares no field (UdonSharp would write
    // its C# default over the program's value), so UdonSharp's inspector shows none, and the SDK's scene processing
    // empties the component's variable table before the program is built into the world (observed, ahead of the
    // callbacks of order 10; the table held the values at order 0). The values are kept across that step, and the
    // fields are drawn under the object's header.
    // Why not a custom Inspector for the stub: UdonSharp registers its own for every behaviour type, and the stub is
    // generated without an editor assembly.
    internal static class TASMStubFields
    {
        private struct Kept
        {
            internal string Symbol;
            internal Type Type;
            internal object Value;
        }

        private static readonly Dictionary<UdonBehaviour, List<Kept>> Held = new Dictionary<UdonBehaviour, List<Kept>>();
        private static readonly HashSet<int> Collapsed = new HashSet<int>();
        // ProgramOf reads the stub's script, which a repaint cannot afford for every component.
        private static readonly Dictionary<int, TASMProgramAsset> Programs = new Dictionary<int, TASMProgramAsset>();

        private static TASMProgramAsset ProgramFor(UnityEngine.Object source)
        {
            if (source == null) return null;
            var id = source.GetInstanceID();
            // A component with no TASM program is remembered too, and a changed project forgets both.
            if (Programs.TryGetValue(id, out var cached)) return cached;
            return Programs[id] = TASMStubSwap.ProgramOf(source);
        }

        // Before the SDK empties the table.
        private sealed class Capture : IProcessSceneWithReport
        {
            public int callbackOrder => -1;

            public void OnProcessScene(Scene scene, BuildReport report) => CaptureScene(scene);
        }

        // After the SDK emptied it (it held the values at order 0 and was empty from 10, nothing was probed between).
        private sealed class Restore : IProcessSceneWithReport
        {
            public int callbackOrder => 20;

            public void OnProcessScene(Scene scene, BuildReport report) => RestoreScene(scene);
        }

        private static void CaptureScene(Scene scene)
        {
            // Why not also scene.isLoaded: it is still false while Unity processes the scene for Play Mode (observed), and
            // the values would be lost there; the root objects are there in both cases.
            if (!scene.IsValid()) return;
            // An entry left by a build that failed before the restore must not come back after a Reset.
            foreach (var stale in new List<UdonBehaviour>(Held.Keys))
                if (stale == null || stale.gameObject.scene == scene) Held.Remove(stale);
            foreach (var root in scene.GetRootGameObjects())
                foreach (var behaviour in root.GetComponentsInChildren<UdonBehaviour>(true))
                {
                    var asset = TASMStubSwap.ProgramOf(behaviour.programSource);
                    if (asset == null || behaviour.publicVariables == null || !string.IsNullOrEmpty(asset.CurrentAssemblyError)) continue;
                    var kept = new List<Kept>();
                    foreach (var field in FieldsOf(asset, false))
                    {
                        if (!behaviour.publicVariables.TryGetVariableValue(field.Symbol, out object stored)) continue;
                        // The program halts on the first read of a value of another type, as for a plain component.
                        if (stored != null && !(stored is UnityEngine.Object held && held == null) && !field.Type.IsInstanceOfType(stored))
                            throw new BuildFailedException(
                                $"Field {field.Symbol} of {behaviour.name} in {scene.path} holds a stored {stored.GetType().Name}, but the program declares {field.Type.Name}; set the field again.");
                        kept.Add(new Kept { Symbol = field.Symbol, Type = field.Type, Value = stored });
                    }
                    if (kept.Count > 0) Held[behaviour] = kept;
                }
        }

        private static void RestoreScene(Scene scene)
        {
            foreach (var pair in new List<KeyValuePair<UdonBehaviour, List<Kept>>>(Held))
            {
                if (pair.Key == null) { Held.Remove(pair.Key); continue; }
                if (pair.Key.gameObject.scene != scene) continue;
                Held.Remove(pair.Key);
                foreach (var kept in pair.Value)
                    if (!pair.Key.publicVariables.TryGetVariableValue(kept.Symbol, out object _))
                        TASMInspectorDefaults.Store(pair.Key, kept.Symbol, kept.Type, kept.Value);
            }
        }

        // The fields a user sets: exported variables that are not the compiler's and that a field below can show.
        private static List<TASMInspectorDefaults.Default> FieldsOf(TASMProgramAsset asset, bool drawable)
        {
            var fields = new List<TASMInspectorDefaults.Default>();
            foreach (var entry in TASMInspectorDefaults.DefaultsOf(asset))
                if (!TASMInspectorDefaults.IsInternal(entry.Symbol) && (!drawable || Drawable(entry.Type))) fields.Add(entry);
            return fields;
        }

        private static bool Drawable(Type type) =>
            type == typeof(double) || type == typeof(float) || type == typeof(int) || type == typeof(long) || type == typeof(bool)
            || type == typeof(string) || type == typeof(Vector2) || type == typeof(Vector3) || type == typeof(Vector4)
            || type == typeof(Color) || typeof(UnityEngine.Object).IsAssignableFrom(type);

        [InitializeOnLoadMethod]
        private static void Register()
        {
            UnityEditor.Editor.finishedDefaultHeaderGUI += OnHeader;
            EditorApplication.projectChanged += Programs.Clear;
        }

        private static void OnHeader(UnityEditor.Editor editor)
        {
            if (EditorApplication.isPlayingOrWillChangePlaymode) return;
            foreach (var target in editor.targets)
                if (target is GameObject gameObject)
                    foreach (var behaviour in gameObject.GetComponents<UdonBehaviour>())
                        DrawFields(behaviour);
        }

        private static void DrawFields(UdonBehaviour behaviour)
        {
            var asset = ProgramFor(behaviour.programSource);
            if (asset == null || behaviour.publicVariables == null || !string.IsNullOrEmpty(asset.CurrentAssemblyError)) return;
            var fields = FieldsOf(asset, true);
            if (fields.Count == 0) return;
            var id = behaviour.GetInstanceID();
            var open = EditorGUILayout.Foldout(!Collapsed.Contains(id), asset.name + " fields", true);
            if (open) Collapsed.Remove(id); else Collapsed.Add(id);
            if (!open) return;
            EditorGUI.indentLevel++;
            foreach (var field in fields)
            {
                var isStored = behaviour.publicVariables.TryGetVariableValue(field.Symbol, out object stored);
                // A stored value of another type (the field's type changed) is shown as the initial value; Reset clears it.
                var shown = isStored && (stored == null || field.Type.IsInstanceOfType(stored)) ? stored : field.Value;
                EditorGUILayout.BeginHorizontal();
                var changed = DrawValue(field.Symbol, field.Type, shown, out object next);
                if (isStored && GUILayout.Button("Reset", GUILayout.Width(50)))
                {
                    behaviour.publicVariables.RemoveVariable(field.Symbol);
                    Mark(behaviour);
                }
                EditorGUILayout.EndHorizontal();
                if (!changed) continue;
                behaviour.publicVariables.RemoveVariable(field.Symbol);
                TASMInspectorDefaults.Store(behaviour, field.Symbol, field.Type, next);
                Mark(behaviour);
            }
            EditorGUI.indentLevel--;
        }

        private static void Mark(UdonBehaviour behaviour)
        {
            EditorUtility.SetDirty(behaviour);
            if (behaviour.gameObject.scene.IsValid()) EditorSceneManager.MarkSceneDirty(behaviour.gameObject.scene);
            if (PrefabUtility.IsPartOfPrefabInstance(behaviour)) PrefabUtility.RecordPrefabInstancePropertyModifications(behaviour);
        }

        private static bool DrawValue(string label, Type type, object value, out object next)
        {
            next = value;
            EditorGUI.BeginChangeCheck();
            if (type == typeof(double)) next = EditorGUILayout.DoubleField(label, value is double d ? d : 0);
            else if (type == typeof(float)) next = EditorGUILayout.FloatField(label, value is float f ? f : 0);
            else if (type == typeof(int)) next = EditorGUILayout.IntField(label, value is int i ? i : 0);
            else if (type == typeof(long)) next = EditorGUILayout.LongField(label, value is long l ? l : 0);
            else if (type == typeof(bool)) next = EditorGUILayout.Toggle(label, value is bool b && b);
            else if (type == typeof(string)) next = EditorGUILayout.TextField(label, value as string ?? "");
            else if (type == typeof(Vector2)) next = EditorGUILayout.Vector2Field(label, value is Vector2 v2 ? v2 : default);
            else if (type == typeof(Vector3)) next = EditorGUILayout.Vector3Field(label, value is Vector3 v3 ? v3 : default);
            else if (type == typeof(Vector4)) next = EditorGUILayout.Vector4Field(label, value is Vector4 v4 ? v4 : default);
            else if (type == typeof(Color)) next = EditorGUILayout.ColorField(label, value is Color c ? c : default);
            else next = EditorGUILayout.ObjectField(label, value as UnityEngine.Object, type, true);
            return EditorGUI.EndChangeCheck();
        }
    }
}
