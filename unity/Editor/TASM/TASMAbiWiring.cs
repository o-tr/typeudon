using System;
using System.Collections.Generic;
using System.Linq;
using UnityEditor;
using UnityEngine;
using UnityEngine.SceneManagement;
using VRC.Udon;

namespace jp.ootr.TASM.Editor
{
    // The batch manifest contains the call requirements, and the installed TASM supplies the
    // actual export type id. Do not infer a receiver from its declared interface or its filename.
    // This is an explicit preflight, not a new mandatory dependency of a self-contained TASM.
    internal static class TASMAbiWiring
    {
        [MenuItem("Tools/TASM/Check ABI Wiring...")]
        private static void CheckOpenScenes()
        {
            var path = EditorUtility.OpenFilePanel("Select TypeUdon batch manifest", "", "json");
            if (string.IsNullOrEmpty(path)) return;
            try
            {
                var behaviours = Enumerable.Range(0, SceneManager.sceneCount)
                    .Select(SceneManager.GetSceneAt).Where(scene => scene.IsValid() && scene.isLoaded)
                    .SelectMany(scene => scene.GetRootGameObjects())
                    .SelectMany(root => root.GetComponentsInChildren<UdonBehaviour>(true));
                var report = Check(path, behaviours);
                foreach (var message in report.Errors) Debug.LogError(message);
                foreach (var message in report.Warnings) Debug.LogWarning(message);
                Debug.Log($"[TASM] ABI preflight: {report.Checked} calls with matching caller evidence, " +
                    $"{report.Skipped} calls/components without complete evidence; " +
                    $"{report.Errors.Length} definite mismatches, {report.Warnings.Length} conditional warnings. " +
                    "Runtime ABI checks still apply.");
            }
            catch (Exception error) { Debug.LogError("[TASM] Cannot check ABI wiring: " + error.Message); }
        }

        private static bool Accepts(TASMAbiManifest.Call call, string typeId)
            => TASMAbiContract.IsA(typeId, call.Prefix) && TASMAbiContract.Accepts(typeId, call.Accepted);

        internal static (string[] Errors, string[] Warnings, int Checked, int Skipped)
            Check(string path, IEnumerable<UdonBehaviour> behaviours)
        {
            var calls = TASMAbiManifest.ReadCalls(path);
            var hashes = new Dictionary<TASMProgramAsset, string>();
            var errors = new List<string>();
            var warnings = new List<string>();
            int checkedCalls = 0, skipped = 0;
            foreach (var caller in behaviours)
            {
                var asset = TASMStubSwap.EffectiveProgram(caller);
                if (asset == null) continue;
                if (!string.IsNullOrEmpty(asset.CurrentAssemblyError)) { skipped++; continue; }
                if (!hashes.TryGetValue(asset, out var hash))
                {
                    // Manifest paths can refer to another machine. Authenticate the source
                    // actually imported into the caller; a stale or different artifact is unknown.
                    hash = asset.ImportedSourceSha256();
                    hashes.Add(asset, hash);
                }
                if (hash == null || !calls.TryGetValue((hash, asset.ProgramName), out var requirements)) { skipped++; continue; }
                var owned = new HashSet<string>(asset.ParsedChildren().Children.Select(child => child.Field), StringComparer.Ordinal);
                foreach (var call in requirements)
                {
                    var mismatches = new List<string>();
                    bool complete = true, compatible = false;
                    void Compare(string field, UdonBehaviour receiver)
                    {
                        // No evidence for a non-TASM program: a hand-written program may implement
                        // the ABI too. Null is a separate runtime check, not an ABI mismatch.
                        var target = TASMStubSwap.EffectiveProgram(receiver);
                        if (target == null || !string.IsNullOrEmpty(target.CurrentAssemblyError))
                        { complete = false; return; }
                        var available = target.DeclaredTypeId();
                        if (Accepts(call, available)) compatible = true;
                        else mismatches.Add($"{field} -> {receiver.name} ({AssetDatabase.GetAssetPath(target)}): " +
                            $"available {available ?? "(no type id)"}");
                    }
                    if (call.OwnProgram) Compare("this", caller);
                    foreach (var field in call.Fields)
                    {
                        if (caller.publicVariables == null ||
                            !caller.publicVariables.TryGetVariableValue(field, out UdonBehaviour receiver))
                        { complete = false; continue; }
                        Compare(field, receiver);
                    }
                    checkedCalls++;
                    if (!complete) skipped++;
                    if (mismatches.Count == 0)
                    {
                        if (!TASMAbiContract.RequiresResult(call.Accepted) || compatible) continue;
                        mismatches.Add("no current wired provider proves the required array result");
                    }
                    var message = $"[TASM] {caller.name} ({AssetDatabase.GetAssetPath(asset)}) {call.Source}: " +
                        $"cross-behaviour ABI mismatch for {call.Prefix} {call.Label}; " +
                        $"expected {string.Join(" or ", call.Accepted)}; {string.Join("; ", mismatches)}";
                    // Only compiler-proven unchanged owned origins are fixed by importer wiring.
                    // Ordinary Inspector references can be overwritten by other programs.
                    if (complete && !compatible && call.AllOwned && call.Fields.All(owned.Contains))
                        errors.Add(message);
                    else warnings.Add(message + "; conditional on current wiring, runtime guard remains.");
                }
            }
            return (errors.Distinct().ToArray(), warnings.Distinct().ToArray(), checkedCalls, skipped);
        }
    }
}
