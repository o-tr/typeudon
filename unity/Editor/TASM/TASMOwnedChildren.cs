using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using UnityEditor;
using UnityEditor.SceneManagement;
using UnityEngine;
using VRC.Udon.Common;
using VRC.Udon;
using VRC.Udon.Editor;
using VRC.Udon.Editor.ProgramSources;

namespace jp.ootr.TASM.Editor
{
    // A program whose header lists children (a field marked @SubBehaviour) gets one child UdonBehaviour
    // per entry and the field is assigned to it, so a user adds one component. The child shares the owner's
    // GameObject when it declares sync mode None or the owner's own synchronized mode, and gets a child
    // GameObject named after the field otherwise. Only the public editor API is used.
    // Why not a runtime AddComponent: UdonBehaviour is not created at runtime in a world.
    // Scene objects are handled from ObjectChangeEvents (SceneOwners below) and by the menu command.
    internal static class TASMOwnedChildren
    {
        private const int MaximumDepth = 8;

        // The objects this importer created in a scene since the last domain reload. Undo brings a deleted one back as
        // the same instance, which is the one case where an object found by name is known to be the recorded child.
        private static readonly HashSet<int> CreatedInstances = new HashSet<int>();

        // Creates what is missing under `root` and assigns every field; false when nothing had to change.
        internal static bool Ensure(GameObject root, bool recordUndo = false)
        {
            // Why not roll back on failure: nothing records the assignments to publicVariables for Undo, and a
            // prefab is written only after the pass. Everything that can be rejected is rejected before the first change.
            var plans = new Dictionary<TASMProgramAsset, List<Planned>>();
            foreach (var behaviour in root.GetComponentsInChildren<UdonBehaviour>(true))
                if (TASMStubSwap.EffectiveProgram(behaviour) is TASMProgramAsset asset)
                    Validate(asset, new List<TASMProgramAsset>(), plans);

            var changed = false;
            // A child program may list children of its own, so the pass repeats until nothing is created.
            // The validation bounds the nesting by MaximumDepth, so this ends after at most that many rounds.
            while (true)
            {
                var round = false;
                foreach (var behaviour in root.GetComponentsInChildren<UdonBehaviour>(true))
                    // A stale child destroyed earlier in this round leaves a destroyed entry in the snapshot.
                    if (behaviour != null) round |= EnsureChildrenOf(behaviour, plans, recordUndo);
                if (!round) return changed;
                changed = true;
            }
        }

        private readonly struct Planned
        {
            internal readonly TASMDocument.OwnedChild Child;
            internal readonly TASMProgramAsset Program;
            internal readonly bool Shared;
            // The child's exported variable that holds its owner, or null.
            internal readonly string OwnerField;
            internal Planned(TASMDocument.OwnedChild child, TASMProgramAsset program, bool shared, string ownerField) { Child = child; Program = program; Shared = shared; OwnerField = ownerField; }
            // What the record stores for this entry; no suffix means a child GameObject.
            internal string Recorded => Child.Program + (Shared ? SharedSuffix : "");
        }

        // Why not check only the programs on the object: a child created in a later round would then fail
        // after the earlier rounds had already changed the hierarchy.
        private static List<Planned> Validate(TASMProgramAsset asset, List<TASMProgramAsset> path, Dictionary<TASMProgramAsset, List<Planned>> plans)
        {
            if (path.Contains(asset))
                throw new InvalidOperationException(AssetDatabase.GetAssetPath(asset) + ": the owned children of this program lead back to it.");
            if (path.Count > MaximumDepth)
                throw new InvalidOperationException(AssetDatabase.GetAssetPath(asset) + ": owned children nest deeper than " + MaximumDepth + " levels.");
            if (!plans.TryGetValue(asset, out var plan))
            {
                plan = PlanOf(asset);
                plans[asset] = plan;
            }
            path.Add(asset);
            foreach (var entry in plan) Validate(entry.Program, path, plans);
            path.RemoveAt(path.Count - 1);
            return plan;
        }

        private const string SharedSuffix = "@shared";

        // A record of a removed field whose child stays only because the source prefab's child is used. It takes no part
        // in renaming, and a later pass over the prefab looks again.
        private const string KeptSuffix = "@kept";

        private static bool IsKept(string recorded) => recorded.EndsWith(KeptSuffix, StringComparison.Ordinal);

        private static string Live(string recorded) => IsKept(recorded) ? recorded.Substring(0, recorded.Length - KeptSuffix.Length) : recorded;

        private static bool IsSharedRecord(string recorded) => Live(recorded).EndsWith(SharedSuffix, StringComparison.Ordinal);

        private static string ProgramOfRecord(string recorded) => IsSharedRecord(recorded) ? Live(recorded).Substring(0, Live(recorded).Length - SharedSuffix.Length) : Live(recorded);

        // Why compare the declared modes and not the components' current ones: a new component starts as Continuous and
        // the mode of one component of a GameObject is copied to its other synchronized components, so only a declared
        // mode that equals the owner's keeps the owner's mode as it is. None is never copied.
        private static bool SharesGameObject(TASMProgramAsset owner, TASMProgramAsset child)
        {
            var declared = child.DeclaredSyncMode();
            return declared == "None" || (declared != null && declared == owner.DeclaredSyncMode());
        }

        private static List<Planned> PlanOf(TASMProgramAsset asset)
        {
            TASMDocument document;
            try { document = asset.ParsedChildren(); }
            catch (Exception error) { throw new InvalidOperationException(AssetDatabase.GetAssetPath(asset) + ": " + error.Message); }

            var plan = new List<Planned>();
            foreach (var child in document.Children)
            {
                var childProgram = FindProgram(asset, child.Program);
                var ownerField = OwnerFieldOf(asset, childProgram);
                plan.Add(new Planned(child, childProgram, SharesGameObject(asset, childProgram), ownerField));
            }
            return plan;
        }

        // The child's `@Owner` variable. The program's own import checked that it is an exported UdonBehaviour
        // variable; what is left is that the owner is of the class the variable was typed as, compared by the whole
        // type id prefix because the calls through it authenticate that and two classes of one name differ in it.
        private static string OwnerFieldOf(TASMProgramAsset owner, TASMProgramAsset child)
        {
            var declared = child.ParsedChildren();
            if (declared.Owner == null) return null;
            var typeId = owner.ParsedChildren().TypeId;
            // The concrete class's id starts with the prefix and writes its layout after it (`prefix;`): a suffix match would take another package's class of that name. An ancestor follows a `|` without one.
            if (typeId == null || (!typeId.StartsWith(declared.OwnerTypeId + ";", StringComparison.Ordinal) && typeId.IndexOf("|" + declared.OwnerTypeId, StringComparison.Ordinal) < 0))
                throw new InvalidOperationException(AssetDatabase.GetAssetPath(child) + ": its owner field " + declared.Owner + " is typed " + declared.OwnerTypeId + ", but it is a sub-behaviour of " + AssetDatabase.GetAssetPath(owner) + ".");
            return declared.Owner;
        }

        private static bool EnsureChildrenOf(UdonBehaviour owner, Dictionary<TASMProgramAsset, List<Planned>> plans, bool recordUndo)
        {
            var asset = TASMStubSwap.EffectiveProgram(owner);
            if (asset == null) return false;
            var plan = plans[asset];
            if (!string.IsNullOrEmpty(asset.CurrentAssemblyError)) throw new InvalidOperationException(asset.CurrentAssemblyError);
            var exported = new HashSet<string>(asset.SerializedProgramAsset.RetrieveProgram().SymbolTable.GetExportedSymbols());

            var created = ReadCreated(owner);
            var changed = CarryRenamed(owner, plan, exported, created, recordUndo, out var unmatched);
            changed |= RemoveStale(owner, exported, created, unmatched, recordUndo);
            foreach (var entry in plan)
            {
                var field = entry.Child.Field;
                var lost = !owner.publicVariables.TryGetVariableValue(field, out UdonBehaviour assigned) || assigned == null;
                // Why nothing else is done to a moved child: the record names no instance, so an object the user assigned on
                // purpose cannot be told from the created one, and changing its program or sync mode could damage it.
                var moved = MovedAway(owner, field, created);
                if (moved != null)
                {
                    // Only the reverse reference is kept in step: the child is still the owner's and its callbacks go through it.
                    if (entry.OwnerField != null && Assign(moved, entry.OwnerField, owner, recordUndo))
                    {
                        Touch(moved);
                        changed = true;
                    }
                    continue;
                }
                // A changed declaration moves the child: the generated one is removed and a new one is made where it belongs now.
                var hadRecord = created.TryGetValue(field, out var recordedBefore);
                // The field is declared again.
                if (hadRecord && IsKept(recordedBefore)) created[field] = recordedBefore = Live(recordedBefore);
                if (hadRecord && IsSharedRecord(recordedBefore) != entry.Shared
                    && owner.publicVariables.TryGetVariableValue(field, out UdonBehaviour displaced) && displaced != null)
                {
                    // Why not copy the values to a new component: references to the old one from elsewhere cannot be followed.
                    if (!HoldsNoUserState(displaced, IsSharedRecord(recordedBefore)) || !DestroyCreated(owner, field, displaced, recordedBefore, recordUndo))
                    {
                        Debug.LogWarning("[TASM] The sub-behaviour " + field + " of " + owner.name + " is placed differently than its program declares now. The importer keeps it because it holds changed settings or cannot be removed; note its values, then remove it by hand before building.", displaced);
                        continue;
                    }
                    created.Remove(field);
                    changed = true;
                    lost = true;
                    hadRecord = false;
                }
                var childBehaviour = FindChild(owner, field, entry.Program, entry.Shared && hadRecord && IsSharedRecord(recordedBefore), entry.Shared, recordUndo, out var retargeted);
                changed |= retargeted;
                // Undoing the deletion of a child leaves the field empty beside the restored object.
                // A shared child has no object of its own to remember, so the record alone vouches for it.
                var restored = lost && childBehaviour != null && created.ContainsKey(field)
                    && (entry.Shared || CreatedInstances.Contains(childBehaviour.gameObject.GetInstanceID()));
                // Why not keep the record for any other object found while the variable names no child: it may be one the
                // user made after deleting the generated one, and the name cannot tell the two apart.
                if (lost && !restored) created.Remove(field);
                if (retargeted && created.ContainsKey(field)) created[field] = entry.Recorded;
                if (childBehaviour == null)
                {
                    if (entry.Shared)
                    {
                        // Why Undo.AddComponent only here: the owner object already exists, so the component is the one new thing.
                        childBehaviour = recordUndo ? Undo.AddComponent<UdonBehaviour>(owner.gameObject) : owner.gameObject.AddComponent<UdonBehaviour>();
                        // Why record after the add: the program is set after the creation was registered, and redo has to bring it back too.
                        Record(childBehaviour, recordUndo);
                        childBehaviour.programSource = entry.Program;
                        Touch(childBehaviour);
                    }
                    else
                    {
                        var childObject = new GameObject(field);
                        childObject.transform.SetParent(owner.transform, false);
                        childBehaviour = childObject.AddComponent<UdonBehaviour>();
                        childBehaviour.programSource = entry.Program;
                        Touch(childBehaviour);
                        // Why register last and only for scene objects: Unity does not save what changes after the registration,
                        // so the object is registered once it is complete, and a prefab is edited in a private scene without Undo.
                        if (recordUndo)
                        {
                            Undo.RegisterCreatedObjectUndo(childObject, "Create owned child " + field);
                            CreatedInstances.Add(childObject.GetInstanceID());
                        }
                    }
                    created[field] = entry.Recorded;
                    changed = true;
                }
                changed |= ApplySyncMode(childBehaviour, entry.Program, recordUndo);
                // Why not record reconnecting a restored child: it would be a new step on top of the undo that restored it,
                // and undoing that step would only empty the field for this pass to fill again.
                changed |= Assign(owner, field, childBehaviour, recordUndo && !restored);
                // The child holds its owner as the owner holds the child; the importer wires both ends.
                if (entry.OwnerField != null && Assign(childBehaviour, entry.OwnerField, owner, recordUndo && !restored))
                {
                    // The child's table changed, so the child is saved too, not only the owner.
                    Touch(childBehaviour);
                    changed = true;
                }
            }
            // A recorded field with no variable and no declaration is gone; one still declared is repaired above.
            var declared = new HashSet<string>(plan.Select(entry => entry.Child.Field));
            foreach (var name in created.Keys.Where(name => !declared.Contains(name) && !IsKept(created[name])).ToList()) created.Remove(name);
            changed |= WriteCreated(owner, created, recordUndo);
            if (changed) Touch(owner);
            return changed;
        }

        // The owner's own record of the fields whose child this importer created, one name per line. It is a
        // string variable the compiler exports from every program that lists children, so the table holds it
        // as a variable of the program and not as a value the behaviour has to ignore.
        // Why not a marker component on the child: a world accepts no script of the project's own, and a
        // component that exists only for the editor would have to be stripped from every build.
        private const string CreatedRecord = TASMDocument.CreatedChildrenRecord;

        // Field to the program name the child was created with: a user who swaps the component for another program
        // keeps the object, because that program is no longer what the importer made.
        private static Dictionary<string, string> ReadCreated(UdonBehaviour owner)
        {
            var created = new Dictionary<string, string>(StringComparer.Ordinal);
            if (owner.publicVariables != null && owner.publicVariables.TryGetVariableValue(CreatedRecord, out string text) && !string.IsNullOrEmpty(text))
                foreach (var line in text.Split('\n'))
                {
                    var separator = line.IndexOf('=');
                    if (separator > 0) created[line.Substring(0, separator)] = line.Substring(separator + 1);
                }
            return created;
        }

        // Rewrites the record; true when it changed.
        private static bool WriteCreated(UdonBehaviour owner, Dictionary<string, string> created, bool recordUndo)
        {
            var before = ReadCreated(owner);
            if (before.Count == created.Count && before.All(pair => created.TryGetValue(pair.Key, out var program) && program == pair.Value)) return false;
            Record(owner, recordUndo);
            var table = owner.publicVariables;
            table.RemoveVariable(CreatedRecord);
            var text = string.Join("\n", created.OrderBy(pair => pair.Key, StringComparer.Ordinal).Select(pair => pair.Key + "=" + pair.Value));
            if (created.Count > 0 && !table.TryAddVariable(new UdonVariable<string>(CreatedRecord, text)))
                throw new InvalidOperationException("Cannot record the owned children of " + owner.name + ".");
            return true;
        }

        private static bool RunsProgram(UdonBehaviour owner, UdonBehaviour behaviour, string program)
        {
            return behaviour.programSource is TASMProgramAsset asset
                && asset.ProgramName == program
                && AssetDatabase.GetAssetPath(asset) == AssetDatabase.GetAssetPath(TASMStubSwap.EffectiveProgram(owner));
        }

        // A renamed field keeps its child: when exactly one recorded field is gone and exactly one new field wants the
        // same program in the same placement, the component moves to the new field, so its values and the references to
        // it stay. `unmatched` receives the gone fields that may have been renamed but cannot be paired, whose
        // children must not be destroyed.
        private static bool CarryRenamed(UdonBehaviour owner, List<Planned> plan, HashSet<string> exported, Dictionary<string, string> created, bool recordUndo, out HashSet<string> unmatched)
        {
            unmatched = new HashSet<string>(StringComparer.Ordinal);
            if (owner.publicVariables == null) return false;
            var gone = new Dictionary<string, UdonBehaviour>(StringComparer.Ordinal);
            foreach (var pair in created)
                if (!exported.Contains(pair.Key) && !IsKept(pair.Value) && owner.publicVariables.TryGetVariableValue(pair.Key, out UdonBehaviour child) && child != null
                    && RunsProgram(owner, child, ProgramOfRecord(pair.Value)) && !ClaimedByOther(owner, child))
                    gone.Add(pair.Key, child);
            var added = plan.Where(entry => !created.ContainsKey(entry.Child.Field)
                && (!owner.publicVariables.TryGetVariableValue(entry.Child.Field, out UdonBehaviour held) || held == null)).ToList();
            // Read before the loop, which moves records to their new fields.
            var programs = gone.Keys.Select(name => ProgramOfRecord(created[name])).ToList();
            var changed = false;
            foreach (var pair in gone)
            {
                var recorded = created[pair.Key];
                var child = pair.Value;
                var successors = added.Where(entry => entry.Child.Program == ProgramOfRecord(recorded)).ToList();
                if (successors.Count == 0) continue;
                var field = successors[0].Child.Field;
                // Why refuse an object that already has the new name: the name is how a child object is found. Another
                // owner's child of that name is told apart by its claim.
                if (successors.Count != 1 || successors[0].Recorded != recorded
                    || programs.Count(program => program == ProgramOfRecord(recorded)) != 1
                    || (!IsSharedRecord(recorded) && owner.transform.Cast<Transform>().Any(other => other.name == field && other != child.transform
                        && !other.GetComponents<UdonBehaviour>().Any(candidate => ClaimedByOther(owner, candidate)))))
                {
                    unmatched.Add(pair.Key);
                    continue;
                }
                Record(owner, recordUndo);
                owner.publicVariables.RemoveVariable(pair.Key);
                Assign(owner, field, child, recordUndo);
                created.Remove(pair.Key);
                created[field] = recorded;
                if (!IsSharedRecord(recorded) && child.transform.parent == owner.transform && child.gameObject.name == pair.Key)
                {
                    if (recordUndo) Undo.RecordObject(child.gameObject, "Rename owned child");
                    child.gameObject.name = field;
                    EditorUtility.SetDirty(child.gameObject);
                    if (PrefabUtility.IsPartOfPrefabInstance(child.gameObject)) PrefabUtility.RecordPrefabInstancePropertyModifications(child.gameObject);
                }
                changed = true;
            }
            return changed;
        }

        // Whether destroying the child, with what it made, loses nothing a user set: every object is as the importer
        // created it and every stored field value is the program's initial one.
        private static bool HoldsNoUserState(UdonBehaviour child, bool shared)
        {
            if (!shared)
            {
                foreach (var nested in child.GetComponentsInChildren<Transform>(true))
                    if (!nested.gameObject.activeSelf || nested.gameObject.layer != 0 || !nested.CompareTag("Untagged")
                        || nested.gameObject.isStatic || nested.localPosition != Vector3.zero
                        || nested.localRotation != Quaternion.identity || nested.localScale != Vector3.one) return false;
                return child.GetComponentsInChildren<UdonBehaviour>(true)
                    .All(behaviour => IsUntouched(behaviour, behaviour.gameObject == child.gameObject && behaviour != child.GetComponent<UdonBehaviour>()));
            }
            if (!IsUntouched(child, true)) return false;
            foreach (var pair in ReadCreated(child))
                if (child.publicVariables.TryGetVariableValue(pair.Key, out UdonBehaviour made) && made != null
                    && !HoldsNoUserState(made, IsSharedRecord(pair.Value))) return false;
            return true;
        }

        // Why no mode check for a shared component: its mode is the owner's or None as the importer set it, and it stays
        // so after the declaration that asked for it was removed.
        private static bool IsUntouched(UdonBehaviour behaviour, bool shared)
        {
            if (!behaviour.enabled || !(behaviour.programSource is TASMProgramAsset asset) || !string.IsNullOrEmpty(asset.CurrentAssemblyError)) return false;
            if (!HasNewInteraction(behaviour)) return false;
            // A new component starts as Continuous; a declared mode is set by the importer and checked at build.
            if (!shared && asset.DeclaredSyncMode() == null && behaviour.SyncMethod != TASMProgramAsset.ToSyncType("Continuous")) return false;
            if (behaviour.publicVariables == null) return true;
            var document = asset.ParsedChildren();
            var wired = new HashSet<string>(document.Children.Select(entry => entry.Field), StringComparer.Ordinal);
            if (document.Owner != null) wired.Add(document.Owner);
            wired.UnionWith(ReadCreated(behaviour).Where(pair => IsKept(pair.Value)).Select(pair => pair.Key));
            var initial = TASMInspectorDefaults.DefaultsOf(asset).ToDictionary(entry => entry.Symbol, entry => entry.Value, StringComparer.Ordinal);
            foreach (var symbol in behaviour.publicVariables.VariableSymbols)
            {
                if (TASMInspectorDefaults.IsInternal(symbol) || wired.Contains(symbol)
                    || !behaviour.publicVariables.TryGetVariableValue(symbol, out object stored)) continue;
                if (stored is UnityEngine.Object reference && reference == null) stored = null;
                if (initial.TryGetValue(symbol, out var expected)
                    ? !StructuralComparisons.StructuralEqualityComparer.Equals(stored, expected)
                    : !TASMInspectorDefaults.IsTypeDefault(stored)) return false;
            }
            return true;
        }

        // Whether the interaction settings are those of a new component.
        private static bool HasNewInteraction(UdonBehaviour behaviour)
        {
            var holder = new GameObject { hideFlags = HideFlags.HideAndDontSave };
            try
            {
                var fresh = holder.AddComponent<UdonBehaviour>();
                return behaviour.interactText == fresh.interactText && behaviour.proximity == fresh.proximity;
            }
            finally { UnityEngine.Object.DestroyImmediate(holder); }
        }

        // Drops the variable of a field the program no longer exports, so the owner no longer points at the old child,
        // and destroys the child when the record says this importer made it and destroying it loses nothing.
        private static bool RemoveStale(UdonBehaviour owner, HashSet<string> exported, Dictionary<string, string> created, HashSet<string> unmatched, bool recordUndo)
        {
            if (owner.publicVariables == null) return false;
            var removed = false;
            // A recorded field whose variable vanished still has its record entry cleared.
            var symbols = owner.publicVariables.VariableSymbols.Concat(created.Keys).Distinct().ToList();
            foreach (var symbol in symbols)
            {
                if (symbol == CreatedRecord || exported.Contains(symbol)) continue;
                var wasCreated = created.TryGetValue(symbol, out var recordedProgram);
                var hasVariable = owner.publicVariables.TryGetVariableValue(symbol, out UdonBehaviour child);
                if (!hasVariable && !wasCreated) continue;
                // Why not on an instance, in a scene or in a variant or containing prefab: it would override what the
                // source prefab still has to decide.
                if (wasCreated && child != null && IsKept(recordedProgram)
                    && FromSourcePrefab(child)) continue;
                if (wasCreated && child != null && editedPrefab != null && !unmatched.Contains(symbol)
                    && HoldsNoUserState(child, IsSharedRecord(recordedProgram))
                    && editedPrefab.IsUsed(DestroyedWith(child, IsSharedRecord(recordedProgram))))
                {
                    removed |= ClearOwnerSlot(child, owner, recordUndo);
                    created[symbol] = Live(recordedProgram) + KeptSuffix;
                    Debug.LogWarning("[TASM] " + symbol + " is no longer an owned child of " + owner.name + ". It is kept while a scene, prefab or asset uses it through this prefab; the build is refused until it is removed.", child);
                    continue;
                }
                if (hasVariable)
                {
                    Record(owner, recordUndo);
                    owner.publicVariables.RemoveVariable(symbol);
                    removed = true;
                }
                created.Remove(symbol);
                // Why not find the child by its name: the user may have deleted the generated object and made another one
                // with that name, and nothing tells the two apart once the variable no longer names the created instance.
                if (child == null)
                {
                    var named = owner.transform.Find(symbol);
                    if (named != null)
                        Debug.LogWarning("[TASM] " + symbol + " is no longer an owned child of " + owner.name + " and its assignment is gone; delete the object " + symbol + " if the importer created it.", named);
                    continue;
                }
                if (wasCreated && !unmatched.Contains(symbol) && HoldsNoUserState(child, IsSharedRecord(recordedProgram))
                    && DestroyCreated(owner, symbol, child, recordedProgram, recordUndo)) continue;
                // The child stays, so it must not keep calling back into an owner that no longer holds it.
                ClearOwnerSlot(child, owner, recordUndo);
                // Why not destroy an object that is not on the record: nothing says this importer made it, so a user's
                // own child that an ordinary serialized field names would be deleted with its components and descendants.
                if (wasCreated && IsSharedRecord(recordedProgram))
                    Debug.LogWarning("[TASM] " + symbol + " is no longer an owned child of " + owner.name + ". Its component is kept so that nothing set on it is lost; the build is refused until you remove it.", child);
                else if (child.transform.parent == owner.transform && child.gameObject.name == symbol)
                    Debug.LogWarning("[TASM] " + symbol + " is no longer an owned child of " + owner.name + ". The object is kept so that nothing set on it is lost; the build is refused until you delete the object " + child.gameObject.name + " (copy its values first).", child);
            }
            return removed;
        }

        private static bool ClearOwnerSlot(UdonBehaviour child, UdonBehaviour owner, bool recordUndo)
        {
            var field = TASMStubSwap.EffectiveProgram(child)?.ParsedChildren().Owner;
            if (field == null || child.publicVariables == null) return false;
            if (!child.publicVariables.TryGetVariableValue(field, out UdonBehaviour held) || held != owner) return false;
            Record(child, recordUndo);
            child.publicVariables.RemoveVariable(field);
            Touch(child);
            return true;
        }

        // Whether a source prefab holds this component, which then only that prefab may remove. Why not ask about the
        // object: a component added to an instance sits on an object of the source, and is not the source's.
        private static bool FromSourcePrefab(UdonBehaviour behaviour) => PrefabUtility.GetCorrespondingObjectFromSource(behaviour) != null;

        // Destroys a child this importer made (a child GameObject, or only the component of a shared one); false when
        // the record does not vouch for what the field names, which then stays.
        private static bool DestroyCreated(UdonBehaviour owner, string field, UdonBehaviour child, string recorded, bool recordUndo)
        {
            if (child == owner || !RunsProgram(owner, child, ProgramOfRecord(recorded)) || ClaimedByOther(owner, child) || FromSourcePrefab(child)) return false;
            if (editedPrefab != null && editedPrefab.IsUsed(DestroyedWith(child, IsSharedRecord(recorded)))) return false;
            if (IsSharedRecord(recorded))
            {
                if (child.gameObject != owner.gameObject) return false;
                DestroyMadeBy(child, recordUndo);
                if (recordUndo) Undo.DestroyObjectImmediate(child);
                else UnityEngine.Object.DestroyImmediate(child);
                return true;
            }
            if (child.transform.parent != owner.transform || child.gameObject.name != field || !IsGenerated(child.gameObject)) return false;
            // The object may be the source's although the component on it was added here.
            if (PrefabUtility.GetCorrespondingObjectFromSource(child.gameObject) != null) return false;
            // Why not DestroyImmediate under Undo: the destruction would stay out of the group, so undoing
            // the change that caused it could not bring the child back.
            if (recordUndo) Undo.DestroyObjectImmediate(child.gameObject);
            else UnityEngine.Object.DestroyImmediate(child.gameObject);
            return true;
        }

        // Why before destroying a shared child: its component goes alone, so the children it made would stay behind
        // unreferenced; a child object takes its own children with it.
        private static void DestroyMadeBy(UdonBehaviour maker, bool recordUndo)
        {
            if (maker.publicVariables == null) return;
            foreach (var pair in ReadCreated(maker))
                if (maker.publicVariables.TryGetVariableValue(pair.Key, out UdonBehaviour made) && made != null)
                    DestroyCreated(maker, pair.Key, made, pair.Value, recordUndo);
        }

        // A generated child the user dragged elsewhere is left where it is: it is still the field's value, and a
        // replacement would leave two active behaviours. Why not move it back: the record names the field and the
        // program, not the instance, so an object the user assigned on purpose could not be told apart, and moving it
        // would also change its world pose.
        private static UdonBehaviour MovedAway(UdonBehaviour owner, string field, Dictionary<string, string> created)
        {
            if (!created.TryGetValue(field, out var recorded)
                || !owner.publicVariables.TryGetVariableValue(field, out UdonBehaviour assigned) || assigned == null
                // A deleted program leaves null behind, which still counts as ours once the record names the field.
                || !(assigned.programSource == null || RunsProgram(owner, assigned, ProgramOfRecord(recorded)))) return null;
            if (IsSharedRecord(recorded) ? assigned.gameObject == owner.gameObject : assigned.transform.parent == owner.transform && assigned.gameObject.name == field) return null;
            var parent = assigned.transform.parent;
            Debug.LogWarning("[TASM] The owned child " + field + " of " + owner.name + " was moved to " + (parent == null ? "the scene root" : parent.name)
                + ". It keeps being used there; move it back to " + owner.name + " or clear the field to have a new one created.", assigned);
            return assigned;
        }

        // Only what the importer makes: the object holds nothing but its behaviour and the behaviours it made, and
        // every child object is one that a behaviour of the object names in its record, so a component or object the
        // user added keeps the whole tree.
        private static bool IsGenerated(GameObject target)
        {
            var components = target.GetComponents<Component>();
            if (components.Length < 2 || !(components[1] is UdonBehaviour first) || TASMStubSwap.EffectiveProgram(first) == null) return false;
            var behaviours = components.Skip(1).Select(component => component as UdonBehaviour).ToList();
            if (behaviours.Any(behaviour => behaviour == null)) return false;
            // Every behaviour but the first is the shared child of another one on this object.
            for (var i = 1; i < behaviours.Count; i++)
                if (!behaviours.Any(maker => maker != behaviours[i] && VouchesFor(maker, behaviours[i], shared: true))) return false;
            foreach (Transform nested in target.transform)
            {
                var named = nested.GetComponents<UdonBehaviour>().FirstOrDefault(candidate => behaviours.Any(maker => VouchesFor(maker, candidate, shared: false)));
                if (named == null || !IsGenerated(nested.gameObject)) return false;
            }
            return true;
        }

        // The record of `maker` names `child` as a generated one with the given placement, and its field holds it.
        private static bool VouchesFor(UdonBehaviour maker, UdonBehaviour child, bool shared)
        {
            if (maker.publicVariables == null) return false;
            foreach (var pair in ReadCreated(maker))
                if (IsSharedRecord(pair.Value) == shared && maker.publicVariables.TryGetVariableValue(pair.Key, out UdonBehaviour held)
                    && ReferenceEquals(held, child) && RunsProgram(maker, child, ProgramOfRecord(pair.Value))
                    && (shared ? child.gameObject == maker.gameObject : child.transform.parent == maker.transform && child.gameObject.name == pair.Key)) return true;
            return false;
        }

        // A program name is local to the root asset, including for nested sub-behaviours.
        internal static TASMProgramAsset FindProgram(TASMProgramAsset owner, string program)
        {
            var path = AssetDatabase.GetAssetPath(owner);
            var found = AssetDatabase.LoadAllAssetsAtPath(path).OfType<TASMProgramAsset>()
                .SingleOrDefault(asset => asset.ProgramName == program && asset.ProgramName.Length != 0);
            if (found == null)
                throw new InvalidOperationException(path + ": missing embedded @SubBehaviour program " + program + ".");
            if (!string.IsNullOrEmpty(found.CurrentAssemblyError))
                throw new InvalidOperationException(path + ": " + found.CurrentAssemblyError);
            return found;
        }

        // The build validator refuses a component whose mode differs from the declared one.
        private static bool ApplySyncMode(UdonBehaviour behaviour, TASMProgramAsset program, bool recordUndo)
        {
            var declared = program.DeclaredSyncMode();
            if (declared == null) return false;
            var expected = TASMProgramAsset.ToSyncType(declared);
            if (behaviour.SyncMethod == expected) return false;
            Record(behaviour, recordUndo);
            behaviour.SyncMethod = expected;
            Touch(behaviour);
            return true;
        }

        // A direct child object named after the field that runs a TASM program. A changed program type
        // retargets that component, so an edit of the source does not leave the old one running.
        private static UdonBehaviour FindChild(UdonBehaviour owner, string field, TASMProgramAsset program, bool recordedShared, bool shared, bool recordUndo, out bool retargeted)
        {
            retargeted = false;
            // Why only the component the field names for a shared child: any other behaviour of the owner's object may be the
            // user's own, and one program can back several fields.
            if (shared)
            {
                owner.publicVariables.TryGetVariableValue(field, out UdonBehaviour named);
                // An empty field beside a recorded component is an undone deletion or a cleared field: reuse the component
                // the record vouches for (same program, on this object, held by no field) instead of adding a second one.
                if (named == null && recordedShared)
                    named = owner.GetComponents<UdonBehaviour>().FirstOrDefault(candidate => candidate != owner && ReferenceEquals(candidate.programSource, program)
                        && !ClaimedByOther(owner, candidate) && !HeldByField(owner, candidate));
                if (named == null || named == owner || named.gameObject != owner.gameObject || ClaimedByOther(owner, named)) return null;
                if (ReferenceEquals(named.programSource, program)) return named;
                if (!(named.programSource == null || named.programSource is TASMProgramAsset)) return null;
                Record(named, recordUndo);
                named.programSource = program;
                Touch(named);
                retargeted = true;
                return named;
            }
            foreach (Transform transform in owner.transform)
            {
                if (transform.name != field) continue;
                foreach (var candidate in transform.GetComponents<UdonBehaviour>())
                {
                    if (ReferenceEquals(candidate.programSource, program) && !ClaimedByOther(owner, candidate)) return candidate;
                    // Only the component the owner's field already names is ours to retarget.
                    // A program that was deleted leaves null behind, so null counts as ours once the field names it.
                    if (owner.publicVariables.TryGetVariableValue(field, out UdonBehaviour named)
                        && ReferenceEquals(named, candidate) && !ClaimedByOther(owner, candidate)
                        && (candidate.programSource == null || candidate.programSource is TASMProgramAsset))
                    {
                        Record(candidate, recordUndo);
                        candidate.programSource = program;
                        Touch(candidate);
                        retargeted = true;
                        return candidate;
                    }
                }
            }
            return null;
        }

        private static bool HeldByField(UdonBehaviour owner, UdonBehaviour candidate)
        {
            if (owner.publicVariables == null) return false;
            foreach (var symbol in owner.publicVariables.VariableSymbols)
                if (owner.publicVariables.TryGetVariableValue(symbol, out UdonBehaviour value) && ReferenceEquals(value, candidate)) return true;
            return false;
        }

        // Two owners on one object that declare the same field name each get their own child.
        private static bool ClaimedByOther(UdonBehaviour owner, UdonBehaviour candidate)
        {
            foreach (var other in owner.GetComponents<UdonBehaviour>())
            {
                if (other == owner || other.publicVariables == null) continue;
                foreach (var symbol in other.publicVariables.VariableSymbols)
                    if (other.publicVariables.TryGetVariableValue(symbol, out UdonBehaviour value) && ReferenceEquals(value, candidate))
                        return true;
            }
            return false;
        }

        // Why record right before every edit and not once up front: registering a created object or destroying one under
        // Undo closes the records that are pending, so what was edited after it stayed out of the step and redo brought
        // the owner back without its fields and its record of the created children.
        private static void Record(UdonBehaviour behaviour, bool recordUndo)
        {
            if (recordUndo) Undo.RecordObject(behaviour, "Create owned children");
        }

        // A change to a component of a scene's prefab instance is lost on reload unless it is recorded as an override.
        private static void Touch(UdonBehaviour behaviour)
        {
            EditorUtility.SetDirty(behaviour);
            if (PrefabUtility.IsPartOfPrefabInstance(behaviour)) PrefabUtility.RecordPrefabInstancePropertyModifications(behaviour);
        }

        // Sets the owner's public variable; false when it already holds this child.
        private static bool Assign(UdonBehaviour owner, string field, UdonBehaviour child, bool recordUndo)
        {
            var table = owner.publicVariables;
            if (table.TryGetVariableValue(field, out UdonBehaviour current) && ReferenceEquals(current, child)) return false;
            Record(owner, recordUndo);
            table.RemoveVariable(field);
            if (!table.TryAddVariable(new UdonVariable<UdonBehaviour>(field, child)))
                throw new InvalidOperationException("Cannot assign the child " + field + " on " + owner.name + ".");
            return true;
        }

        // Writes the prefab only when something changed, so the import that the write causes finds nothing to do.
        internal static void EnsurePrefab(string path)
        {
            var root = PrefabUtility.LoadPrefabContents(path);
            try
            {
                editedPrefab = new EditedPrefab(path, root);
                if (Ensure(root)) PrefabUtility.SaveAsPrefabAsset(root, path);
            }
            finally
            {
                editedPrefab = null;
                PrefabUtility.UnloadPrefabContents(root);
            }
        }

        // Set while EnsurePrefab edits a source prefab.
        private static EditedPrefab editedPrefab;

        // Destroying an object of a source prefab also destroys what instances and variants set on it, and the source
        // itself shows none of that.
        private sealed class EditedPrefab
        {
            private readonly string path;
            // Objects of the loaded contents to their file ids in the asset, taken before the pass changes anything.
            private readonly Dictionary<UnityEngine.Object, long> ids = new Dictionary<UnityEngine.Object, long>();

            internal EditedPrefab(string path, GameObject contents)
            {
                this.path = path;
                Map(contents.transform, AssetDatabase.LoadAssetAtPath<GameObject>(path).transform);
            }

            private void Map(Transform loaded, Transform stored)
            {
                Add(loaded.gameObject, stored.gameObject);
                var components = loaded.GetComponents<Component>();
                var storedComponents = stored.GetComponents<Component>();
                for (var i = 0; i < components.Length && i < storedComponents.Length; i++) Add(components[i], storedComponents[i]);
                for (var i = 0; i < loaded.childCount && i < stored.childCount; i++) Map(loaded.GetChild(i), stored.GetChild(i));
            }

            private void Add(UnityEngine.Object loaded, UnityEngine.Object stored)
            {
                if (loaded != null && stored != null && AssetDatabase.TryGetGUIDAndLocalFileIdentifier(stored, out string _, out long id))
                    ids[loaded] = id;
            }

            // Why not count these: the SDK writes this override on every instance, from the program source.
            private static readonly System.Text.RegularExpressions.Regex CopiedPrograms = new System.Text.RegularExpressions.Regex(
                @"- target: \{[^}]*\}\s+propertyPath: serializedProgramAsset\s+value:[^\n]*\n\s+objectReference: \{[^}]*\}");

            // Whether something may hold one of these objects through this prefab. Scenes, prefabs and `.asset` files
            // of the project and its packages are searched, and what is open and not saved. Why not other asset kinds:
            // they are not expected to name an object inside a prefab.
            internal bool IsUsed(IEnumerable<UnityEngine.Object> objects)
            {
                var guid = AssetDatabase.AssetPathToGUID(path);
                // A missing script leaves a null component.
                var targets = objects.Where(found => found != null && ids.ContainsKey(found)).Select(found => ids[found]).ToList();
                if (targets.Count == 0) return false;
                // Unity writes an override, an added object and a reference as `fileID: n, guid: g`, and may break
                // the line between the two. A variant or a containing prefab counts as a use by itself, because its
                // own users name the objects by other ids.
                var named = new System.Text.RegularExpressions.Regex("fileID: (" + string.Join("|", targets) + @"),\s+guid: " + guid);
                var contained = new System.Text.RegularExpressions.Regex(@"m_SourcePrefab: \{fileID: -?\d+,\s+guid: " + guid);
                foreach (var other in AssetDatabase.GetAllAssetPaths())
                {
                    var scene = other.EndsWith(".unity", StringComparison.OrdinalIgnoreCase);
                    var prefab = other.EndsWith(".prefab", StringComparison.OrdinalIgnoreCase);
                    if (other == path || !(scene || prefab || other.EndsWith(".asset", StringComparison.OrdinalIgnoreCase))
                        || !AssetDatabase.GetDependencies(other, false).Contains(path)) continue;
                    var text = File.ReadAllText(Path.GetFullPath(other));
                    // A binary file cannot be searched.
                    if (!text.StartsWith("%YAML", StringComparison.Ordinal) || named.IsMatch(CopiedPrograms.Replace(text, ""))
                        || (prefab && contained.IsMatch(text))) return true;
                }
                return UsedUnsaved(targets);
            }

            // What an open scene or prefab stage has not saved is in no file.
            private bool UsedUnsaved(List<long> targets)
            {
                var scenes = Enumerable.Range(0, UnityEngine.SceneManagement.SceneManager.sceneCount)
                    .Select(UnityEngine.SceneManagement.SceneManager.GetSceneAt).ToList();
                var stage = PrefabStageUtility.GetCurrentPrefabStage();
                if (stage != null) scenes.Add(stage.scene);
                var wanted = new HashSet<long>(targets);
                bool IsTarget(UnityEngine.Object found) =>
                    found != null && AssetDatabase.TryGetGUIDAndLocalFileIdentifier(found, out string guid, out long id)
                    && guid == AssetDatabase.AssetPathToGUID(path) && wanted.Contains(id);
                bool Refers(UnityEngine.Object component)
                {
                    if (component == null) return false;
                    var property = new SerializedObject(component).GetIterator();
                    while (property.Next(true))
                        if (property.propertyType == SerializedPropertyType.ObjectReference && IsTarget(property.objectReferenceValue)) return true;
                    return false;
                }
                if (Resources.FindObjectsOfTypeAll<ScriptableObject>().Any(asset =>
                        EditorUtility.IsPersistent(asset) && EditorUtility.IsDirty(asset) && Refers(asset))) return true;
                return scenes.Where(scene => scene.isLoaded && scene.isDirty)
                    .SelectMany(scene => scene.GetRootGameObjects())
                    .SelectMany(root => root.GetComponentsInChildren<Transform>(true))
                    .Any(found => (PrefabUtility.IsAnyPrefabInstanceRoot(found.gameObject)
                            && PrefabUtility.GetPrefabAssetPathOfNearestInstanceRoot(found.gameObject) == path)
                        || found.GetComponents<Component>().Any(Refers));
            }
        }

        // What destroying the child takes with it.
        private static IEnumerable<UnityEngine.Object> DestroyedWith(UdonBehaviour child, bool shared)
        {
            if (!shared)
                return child.GetComponentsInChildren<Transform>(true)
                    .SelectMany(found => found.GetComponents<Component>().Cast<UnityEngine.Object>().Append(found.gameObject));
            var found = new List<UnityEngine.Object> { child };
            if (child.publicVariables != null)
                foreach (var pair in ReadCreated(child))
                    if (child.publicVariables.TryGetVariableValue(pair.Key, out UdonBehaviour made) && made != null)
                        found.AddRange(DestroyedWith(made, IsSharedRecord(pair.Value)));
            return found;
        }

        [MenuItem("Tools/TASM/Create Owned Children")]
        private static void CreateAll()
        {
            ProcessPrefabs(PrefabsUsingPrograms());
            EnsureSceneObjects(AllOwners());
        }

        private static IEnumerable<GameObject> AllOwners() =>
            UnityEngine.Object.FindObjectsByType<UdonBehaviour>(FindObjectsInactive.Include, FindObjectsSortMode.None).Select(behaviour => behaviour.gameObject);

        // Objects of the open scenes. A prefab stage is skipped because its prefab is written by the prefab pass,
        // and Play Mode is skipped because what it creates would be thrown away on exit.
        private static void EnsureSceneObjects(IEnumerable<GameObject> objects, bool recordUndo = false)
        {
            if (EditorApplication.isPlayingOrWillChangePlaymode) return;
            foreach (var target in objects.ToList())
            {
                // An earlier owner's pass may have destroyed this one as a stale child.
                if (target == null || EditorUtility.IsPersistent(target) || PrefabStageUtility.GetPrefabStage(target) != null) continue;
                try
                {
                    if (Ensure(target, recordUndo)) EditorSceneManager.MarkSceneDirty(target.scene);
                }
                catch (Exception error) { Debug.LogError("[TASM] " + error.Message, target); }
            }
        }

        // Why not run inside the change callback: the pass creates and destroys objects, which a callback of the
        // change stream must not do. The ids are resolved one delayCall later, and the changes the pass makes
        // arrive here again and find nothing to do.
        [InitializeOnLoad]
        private static class SceneOwners
        {
            private static readonly HashSet<int> Pending = new HashSet<int>();
            private static int group = -1;

            static SceneOwners() { ObjectChangeEvents.changesPublished += OnChanges; }

            private static void OnChanges(ref ObjectChangeEventStream stream)
            {
                if (EditorApplication.isPlayingOrWillChangePlaymode) return;
                var before = Pending.Count;
                for (var i = 0; i < stream.length; i++)
                {
                    switch (stream.GetEventType(i))
                    {
                        case ObjectChangeKind.CreateGameObjectHierarchy:
                            stream.GetCreateGameObjectHierarchyEvent(i, out var created);
                            Pending.Add(created.instanceId);
                            break;
                        case ObjectChangeKind.ChangeGameObjectStructure:
                            stream.GetChangeGameObjectStructureEvent(i, out var structure);
                            Pending.Add(structure.instanceId);
                            break;
                        // A deleted generated child leaves its field null, so the surviving owner is looked at again.
                        case ObjectChangeKind.DestroyGameObjectHierarchy:
                            stream.GetDestroyGameObjectHierarchyEvent(i, out var destroyed);
                            if (destroyed.parentInstanceId != 0) Pending.Add(destroyed.parentInstanceId);
                            break;
                        // A child dragged elsewhere leaves its old owner with a field outside the generated hierarchy.
                        case ObjectChangeKind.ChangeGameObjectParent:
                            stream.GetChangeGameObjectParentEvent(i, out var moved);
                            Pending.Add(moved.instanceId);
                            if (moved.previousParentInstanceId != 0) Pending.Add(moved.previousParentInstanceId);
                            break;
                        // The program of an owner that is assigned or replaced in the Inspector.
                        case ObjectChangeKind.ChangeGameObjectOrComponentProperties:
                            stream.GetChangeGameObjectOrComponentPropertiesEvent(i, out var properties);
                            if (EditorUtility.InstanceIDToObject(properties.instanceId) is UdonBehaviour) Pending.Add(properties.instanceId);
                            break;
                    }
                }
                if (before == 0 && Pending.Count > 0)
                {
                    group = Undo.GetCurrentGroup();
                    EditorApplication.delayCall += Flush;
                }
            }

            private static void Flush()
            {
                var targets = new List<GameObject>();
                foreach (var id in Pending)
                {
                    var found = EditorUtility.InstanceIDToObject(id);
                    var target = found is Component component ? component.gameObject : found as GameObject;
                    if (target == null) continue;
                    // A change to a generated child is reconciled from its owner, which holds the program it must run.
                    for (var parent = target.transform.parent; parent != null; parent = parent.parent)
                        if (parent.GetComponent<UdonBehaviour>() != null) target = parent.gameObject;
                    if (target.GetComponentsInChildren<UdonBehaviour>(true).Any(behaviour => TASMStubSwap.EffectiveProgram(behaviour) != null))
                        targets.Add(target);
                }
                Pending.Clear();
                EnsureSceneObjects(targets, true);
                Undo.FlushUndoRecordObjects();
                // One Undo step with the change that caused the pass, so undoing an added owner takes its children along.
                if (group >= 0) Undo.CollapseUndoOperations(group);
                group = -1;
            }
        }

        // Why not AssetDatabase.GetDependencies: it lists every prefab a prefab references, so a reference
        // cycle between a nested source and its container could reverse the order. Only the base of a variant
        // and the sources of nested instances have to be saved first, and those edges cannot form a cycle.
        private static IEnumerable<string> ContainedPrefabs(string path)
        {
            var root = AssetDatabase.LoadAssetAtPath<GameObject>(path);
            if (root == null) yield break;
            var found = new List<GameObject> { PrefabUtility.GetCorrespondingObjectFromSource(root) };
            foreach (var child in root.GetComponentsInChildren<Transform>(true))
                if (child.gameObject != root && PrefabUtility.IsAnyPrefabInstanceRoot(child.gameObject))
                    found.Add(PrefabUtility.GetCorrespondingObjectFromSource(child.gameObject));
            foreach (var source in found)
            {
                if (source == null) continue;
                var sourcePath = AssetDatabase.GetAssetPath(source);
                if (sourcePath != path && sourcePath.EndsWith(".prefab", StringComparison.Ordinal)) yield return sourcePath;
            }
        }

        private static int DependencyDepth(string path, Dictionary<string, int> known)
        {
            if (known.TryGetValue(path, out var depth)) return depth;
            foreach (var contained in ContainedPrefabs(path))
                depth = Math.Max(depth, DependencyDepth(contained, known) + 1);
            known[path] = depth;
            return depth;
        }

        // Why dependencies and not a load: the dependency list comes from the asset database, so choosing the
        // prefabs that reference a program costs no prefab load, and a project's unrelated prefabs stay untouched.
        // `programs` limits the pass to prefabs that depend on one of those .tasm paths; null accepts any .tasm.
        private static List<string> PrefabsUsingPrograms(ICollection<string> programs = null)
        {
            // A component placed through its generated stub depends on the stub's program asset, which does not
            // depend on the .tasm, so each .asset dependency is mapped to the program its stub runs.
            var stubs = new Dictionary<string, string>();
            string ProgramPath(string dependency)
            {
                if (dependency.EndsWith(".tasm", StringComparison.Ordinal)) return dependency;
                if (!dependency.EndsWith(".asset", StringComparison.Ordinal)) return null;
                if (!stubs.TryGetValue(dependency, out var path))
                {
                    var program = TASMStubSwap.ProgramOf(AssetDatabase.LoadMainAssetAtPath(dependency));
                    stubs[dependency] = path = program == null ? null : AssetDatabase.GetAssetPath(program);
                }
                return path;
            }
            return AssetDatabase.FindAssets("t:Prefab").Select(AssetDatabase.GUIDToAssetPath)
                .Where(prefab => AssetDatabase.GetDependencies(prefab, true).Select(ProgramPath)
                    .Any(path => path != null && (programs == null || programs.Contains(path))))
                .ToList();
        }

        private static void ProcessPrefabs(IEnumerable<string> paths)
        {
            var depths = new Dictionary<string, int>();
            var ordered = paths.Distinct().OrderBy(path => DependencyDepth(path, depths)).ToList();
            foreach (var path in ordered)
            {
                try { EnsurePrefab(path); }
                catch (Exception error) { Debug.LogError("[TASM] Cannot create owned children of " + path + ". " + error.Message); }
            }
        }

        // Why SessionState: leaving Play Mode with domain reload resets every static, so the request has to
        // outlive the reload and be found again by the static constructor below.
        private const string DeferredKey = "TASM.OwnedChildren.Deferred";

        // Work that arrives during Play Mode waits for Edit Mode instead of being dropped. The replay looks at
        // everything again, which is what an import asks for anyway.
        private static void Run(IEnumerable<string> paths, bool scenes)
        {
            if (EditorApplication.isPlayingOrWillChangePlaymode)
            {
                SessionState.SetBool(DeferredKey, true);
                WaitForEditMode();
                return;
            }
            ProcessPrefabs(paths);
            if (scenes) EnsureSceneObjects(AllOwners());
        }

        private static void WaitForEditMode()
        {
            EditorApplication.playModeStateChanged -= RunDeferred;
            EditorApplication.playModeStateChanged += RunDeferred;
        }

        private static void RunDeferred(PlayModeStateChange change)
        {
            if (change != PlayModeStateChange.EnteredEditMode) return;
            EditorApplication.playModeStateChanged -= RunDeferred;
            Replay();
        }

        private static void Replay()
        {
            SessionState.SetBool(DeferredKey, false);
            ProcessPrefabs(PrefabsUsingPrograms());
            EnsureSceneObjects(AllOwners());
        }

        [InitializeOnLoad]
        private static class ReplayAfterReload
        {
            static ReplayAfterReload()
            {
                if (!SessionState.GetBool(DeferredKey, false)) return;
                if (EditorApplication.isPlayingOrWillChangePlaymode) WaitForEditMode();
                else EditorApplication.delayCall += Replay;
            }
        }

        private sealed class AfterImport : AssetPostprocessor
        {
            private static void OnPostprocessAllAssets(string[] imported, string[] deleted, string[] moved, string[] movedFrom)
            {
                var prefabs = imported.Where(path => path.EndsWith(".prefab", StringComparison.Ordinal)).ToList();
                var programs = imported.Where(path => path.EndsWith(".tasm", StringComparison.Ordinal)).ToList();
                var program = programs.Count > 0;
                // A changed program may have gained children, so the prefabs that use it and every open scene are looked at again.
                if (program) prefabs = prefabs.Union(PrefabsUsingPrograms(programs)).ToList();
                if (prefabs.Count == 0 && !program) return;
                EditorApplication.delayCall += () =>
                {
                    Run(prefabs, program);
                };
            }
        }
    }
}
