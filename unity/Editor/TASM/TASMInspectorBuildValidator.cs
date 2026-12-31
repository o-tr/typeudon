using System;
using System.Collections.Generic;
using System.Linq;
using UnityEditor;
using UnityEditor.Build;
using UnityEditor.Build.Reporting;
using UnityEngine;
using UnityEngine.SceneManagement;
using VRC.Udon;
using VRC.Udon.Editor.ProgramSources;

namespace jp.ootr.TASM.Editor
{
    internal sealed class TASMInspectorBuildValidator : IProcessSceneWithReport
    {
        public int callbackOrder => int.MaxValue;

        [InitializeOnLoadMethod]
        private static void RegisterPlayModeValidation()
        {
            EditorApplication.playModeStateChanged += state =>
            {
                if (state != PlayModeStateChange.ExitingEditMode) return;
                try
                {
                    var validator = new TASMInspectorBuildValidator();
                    for (int index = 0; index < SceneManager.sceneCount; index++)
                    {
                        TASMInspectorDefaults.RefreshInternal(SceneManager.GetSceneAt(index));
                        validator.OnProcessScene(SceneManager.GetSceneAt(index), null);
                    }
                }
                catch (BuildFailedException error)
                {
                    Debug.LogError(error.Message);
                    EditorApplication.isPlaying = false;
                }
            };
        }

        public void OnProcessScene(Scene scene, BuildReport report)
        {
            try { ValidateScene(scene); }
            catch (BuildFailedException) { throw; }
            catch (Exception error)
            { throw new BuildFailedException("Cannot validate TASM Inspector values: " + error.Message); }
        }

        private static void ValidateScene(Scene scene)
        {
            if (!scene.IsValid() || !scene.isLoaded) return;
            var roots = scene.GetRootGameObjects();
            var wired = new List<(UdonBehaviour, TASMProgramAsset, string)>();
            wired.AddRange(ValidateObjects(roots, scene.path));
            var prefabPaths = new HashSet<string>(StringComparer.Ordinal);
            foreach (var dependency in EditorUtility.CollectDependencies(roots))
            {
                var path = AssetDatabase.GetAssetPath(dependency);
                if (path.EndsWith(".prefab", StringComparison.OrdinalIgnoreCase)) prefabPaths.Add(path);
            }
            foreach (var root in roots)
                foreach (var behaviour in root.GetComponentsInChildren<UdonBehaviour>(true))
                {
                    var variables = behaviour.publicVariables;
                    if (variables == null) continue;
                    foreach (var symbol in variables.VariableSymbols)
                        if (variables.TryGetVariableValue(symbol, out object value))
                            AddLivePrefabReferences(value, prefabPaths);
                }
            if (!string.IsNullOrEmpty(scene.path))
                foreach (var path in AssetDatabase.GetDependencies(scene.path, true))
                    if (path.EndsWith(".prefab", StringComparison.OrdinalIgnoreCase)) prefabPaths.Add(path);
            foreach (var path in prefabPaths.ToArray())
                foreach (var dependency in AssetDatabase.GetDependencies(path, true))
                    if (dependency.EndsWith(".prefab", StringComparison.OrdinalIgnoreCase)) prefabPaths.Add(dependency);
            foreach (var path in prefabPaths)
            {
                var prefab = AssetDatabase.LoadAssetAtPath<GameObject>(path);
                if (prefab == null) throw new BuildFailedException("Cannot validate referenced prefab " + path);
                wired.AddRange(ValidateObjects(new[] { prefab }, path));
            }
            ValidateWiring(wired);
        }

        private static string ClassName(string prefix)
        {
            int start = prefix.LastIndexOf('#') + 1, end = prefix.IndexOf('(', start);
            return end < 0 ? prefix : prefix.Substring(start, end - start);
        }

        // Every program of the build is compared with every call that any of them makes, whatever wire the
        // reference takes at run time, so a mix of program versions is refused too.
        private static void ValidateWiring(List<(UdonBehaviour, TASMProgramAsset, string)> wired)
        {
            var calls = new List<(TASMDocument.BehaviourCall Call, string Caller)>();
            foreach (var (behaviour, asset, path) in wired)
                foreach (var call in asset.ParsedChildren().Calls)
                    calls.Add((call, $"{behaviour.name} in {path}"));
            var resultCalls = calls.Where(entry => TASMAbiContract.RequiresResult(entry.Call.Accepted))
                .ToLookup(entry => entry.Call.Target, StringComparer.Ordinal);
            var resultProviders = new HashSet<TASMDocument.BehaviourCall>();
            foreach (var (behaviour, asset, path) in wired)
            {
                var typeId = asset.DeclaredTypeId();
                foreach (var (call, caller) in calls)
                {
                    if (!TASMAbiContract.IsA(typeId, call.Target)) continue;
                    if (!TASMAbiContract.Accepts(typeId, call.Accepted))
                        throw new BuildFailedException(
                            $"{behaviour.name} in {path} does not export {call.Method} as {caller} calls it; compile the two programs together.");
                    if (TASMAbiContract.RequiresResult(call.Accepted)) resultProviders.Add(call);
                }
                foreach (var reference in asset.ParsedChildren().References)
                {
                    // An interface that nothing calls may have no program that lists it.
                    if (reference.Value.StartsWith("&", StringComparison.Ordinal)
                        && !calls.Any(entry => entry.Call.Target == reference.Value)) continue;
                    if (behaviour.publicVariables == null
                        || !behaviour.publicVariables.TryGetVariableValue(reference.Key, out object stored)) continue;
                    var held = stored is Array elements ? elements.Cast<object>() : new[] { stored };
                    foreach (var value in held)
                    {
                        if (!(value is UnityEngine.Object target) || target == null) continue;
                        var program = target is UdonBehaviour other ? TASMStubSwap.EffectiveProgram(other) : null;
                        if (program == null || !TASMAbiContract.IsA(program.DeclaredTypeId(), reference.Value))
                            throw new BuildFailedException(
                                $"Field {reference.Key} of {behaviour.name} in {path} holds {target.name}, which does not run a {ClassName(reference.Value)} program.");
                        foreach (var (call, caller) in resultCalls[reference.Value])
                            if (!TASMAbiContract.Accepts(program.DeclaredTypeId(), call.Accepted))
                                throw new BuildFailedException(
                                    $"Field {reference.Key} of {behaviour.name} in {path} holds {target.name}, which does not prove the result of {call.Method} as {caller} calls it.");
                    }
                }
            }
            foreach (var (call, caller) in calls)
                if (TASMAbiContract.RequiresResult(call.Accepted) && !resultProviders.Contains(call))
                    throw new BuildFailedException(
                        $"No program in the build proves the array result of {call.Method} as {caller} calls it; compile and wire the matching provider.");
        }

        private static void AddLivePrefabReferences(object value, HashSet<string> paths)
        {
            if (value is UnityEngine.Object reference && reference != null)
            {
                var path = AssetDatabase.GetAssetPath(reference);
                if (path.EndsWith(".prefab", StringComparison.OrdinalIgnoreCase)) paths.Add(path);
            }
            else if (value is Array elements)
            {
                var elementType = elements.GetType().GetElementType();
                if (elementType != typeof(object) && !elementType.IsInterface
                    && !typeof(UnityEngine.Object).IsAssignableFrom(elementType)) return;
                foreach (var element in elements)
                    if (element is UnityEngine.Object item && item != null)
                    {
                        var path = AssetDatabase.GetAssetPath(item);
                        if (path.EndsWith(".prefab", StringComparison.OrdinalIgnoreCase)) paths.Add(path);
                    }
            }
        }

        // Returns each behaviour with its program, for the checks that span the whole build.
        private static List<(UdonBehaviour, TASMProgramAsset, string)> ValidateObjects(IEnumerable<GameObject> roots, string path)
        {
            var programs = new Dictionary<UdonBehaviour, TASMProgramAsset>();
            foreach (var behaviour in roots.SelectMany(root => root.GetComponentsInChildren<UdonBehaviour>(true)))
            {
                var program = TASMStubSwap.EffectiveProgram(behaviour);
                if (program != null) programs[behaviour] = program;
            }
            var behaviours = programs.Keys.ToArray();
            foreach (var behaviour in behaviours)
                Validate(behaviour, programs[behaviour], path);
            var local = new HashSet<UdonBehaviour>(behaviours);
            var owned = new HashSet<UdonBehaviour>();
            void Visit(UdonBehaviour owner)
            {
                var asset = programs[owner];
                foreach (var field in asset.ParsedChildren().Children)
                {
                    owner.publicVariables.TryGetVariableValue(field.Field, out UdonBehaviour child);
                    if (!local.Contains(child))
                        throw new BuildFailedException($"Owned @SubBehaviour {field.Field} of {owner.name} in {path} is outside its scene or prefab.");
                    if (!owned.Add(child))
                        throw new BuildFailedException($"A @SubBehaviour in {path} is held by more than one field.");
                    Visit(child);
                }
            }
            foreach (var root in behaviours.Where(b => !programs[b].ParsedChildren().SubBehaviour))
                Visit(root);
            foreach (var child in behaviours.Where(b => programs[b].ParsedChildren().SubBehaviour))
                if (!owned.Contains(child))
                    throw new BuildFailedException($"A sub-behaviour on {child.name} in {path} must be held by a @SubBehaviour field, not attached as a root.");
            return behaviours.Select(behaviour => (behaviour, programs[behaviour], path)).ToList();
        }

        internal static void Validate(UdonBehaviour behaviour, TASMProgramAsset asset, string path)
        {
            string declaredSyncMode;
            try { declaredSyncMode = asset.DeclaredSyncMode(); }
            catch (Exception exception)
            { throw new BuildFailedException($"Invalid TASM program on {path}: {exception.Message}"); }
            // Why not apply the mode here: a build step that edits a component would dirty prefab
            // assets, and a wrong mode changes what the world does, so it is refused instead.
            if (declaredSyncMode != null && behaviour.SyncMethod != TASMProgramAsset.ToSyncType(declaredSyncMode))
                throw new BuildFailedException(
                    $"Sync mode {behaviour.SyncMethod} on {behaviour.name} in {path} differs from the {declaredSyncMode} that the program declares; set it in the Inspector.");
            IReadOnlyList<TASMDocument.OwnedChild> children;
            try { children = asset.ParsedChildren().Children; }
            catch (Exception exception)
            { throw new BuildFailedException($"Invalid TASM program on {path}: {exception.Message}"); }
            IReadOnlyDictionary<string, HashSet<string>> choices;
            try { choices = asset.StringChoices(); }
            catch (Exception exception)
            { throw new BuildFailedException($"Invalid TASM program on {path}: {exception.Message}"); }
            // Why a check and not a popup: a stored entry reaches the program unchanged, so a value outside the
            // field's type would break what the compiler assumed about the string.
            foreach (var field in choices)
            {
                if (behaviour.publicVariables == null
                    || !behaviour.publicVariables.TryGetVariableValue(field.Key, out object stored)
                    || (stored is string text && field.Value.Contains(text))) continue;
                var shown = stored == null ? "null" : "\"" + stored + "\"";
                throw new BuildFailedException(
                    $"Field {field.Key} of {behaviour.name} in {path} holds {shown}, which is not one of: {string.Join(", ", field.Value)}.");
            }
            // Scene objects were refreshed before this check; a prefab asset is not edited by a build.
            var stale = TASMInspectorDefaults.StaleInternal(behaviour, asset);
            if (stale != null)
                throw new BuildFailedException(
                    $"{behaviour.name} in {path} stores {stale} from another version of its program; select that object in the Inspector.");
            // A component keeps what it stored for a field whose type the program has since changed, and the program
            // halts on the first read of a value of another type.
            if (behaviour.publicVariables != null)
                foreach (var declared in UdonProgramAssembler.DeclaredTypes(asset.ParsedChildren().Assembly))
                {
                    if (!behaviour.publicVariables.TryGetVariableValue(declared.Key, out object stored)
                        || stored == null || (stored is UnityEngine.Object held && held == null)) continue;
                    var type = UdonProgramAssembler.TypeNamed(declared.Value);
                    if (type == null || type.IsInstanceOfType(stored)) continue;
                    throw new BuildFailedException(
                        $"Field {declared.Key} of {behaviour.name} in {path} holds a stored {stored.GetType().Name}, but the program declares {declared.Value}; open the component in the Inspector and set the field again.");
                }
            foreach (var child in children)
                if (behaviour.publicVariables == null
                    || !behaviour.publicVariables.TryGetVariableValue(child.Field, out UdonBehaviour target) || target == null
                    || target.programSource != TASMOwnedChildren.FindProgram(asset, child.Program))
                    throw new BuildFailedException(
                        $"Owned child {child.Field} of {behaviour.name} in {path} is missing or has no program; run Tools/TASM/Create Owned Children and check the console.");
        }
    }
}
