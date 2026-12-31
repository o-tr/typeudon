using System;
using System.Text;
using System.IO;
using System.Collections.Generic;

namespace jp.ootr.TASM.Editor
{
    // What the importer writes into the generated stub folder for the programs in the project: the
    // stubs to write, the generated files that no program asks for any more, and the programs that
    // cannot have one. It decides from names and text only, so it runs outside Unity.
    internal static class TASMStubPlan
    {
        internal sealed class Source
        {
            internal string TasmPath, ClassName, TypeId, SyncMode;
            // The C# namespace the program declares for its stub, or null. A class name collides only
            // within one namespace; a program that does not load has none known (see Invalid).
            internal string Namespace;
            // The program does not load right now; its stub stays as it is, so the script keeps its
            // identity (scenes and prefabs refer to it) while the program is being fixed.
            internal bool Invalid;
            // A stub the compiler wrote beside the program is already in the project, and a second
            // declaration of the class would not compile; the class name stays reserved.
            internal bool HasCompanionStub;
            // The text of that script. A stub that typeudon generated (it starts with the marker) is how a
            // package ships its stub before the first compile, when the importer has not run yet.
            internal string CompanionText;
            // A variant of another class's program (constructor arguments): it declares no type of
            // its file's name, and the owner places it from its asset, so it gets no stub.
            internal bool Derived;
        }

        internal sealed class Result
        {
            // File name (`<Class>.cs`) to its text, only where it differs from what the folder holds.
            internal readonly Dictionary<string, string> Write = new Dictionary<string, string>(StringComparer.Ordinal);
            // Generated files nothing asks for.
            internal readonly List<string> Delete = new List<string>();
            internal readonly List<string> Errors = new List<string>();
            // The methods the written stubs leave out, one line for each program. Why only the written ones: a
            // pass runs after every script reload, and would repeat the message for stubs that did not change.
            internal readonly List<string> LeftOut = new List<string>();
            // Class name to the program that runs in place of its stub.
            internal readonly Dictionary<string, string> TasmByClass = new Dictionary<string, string>(StringComparer.Ordinal);
        }

        // `existing` maps the file names the stub folder holds to their text. Why programs are
        // matched ignoring case but files exactly: two classes that differ only in case would share
        // a file on a case-insensitive file system, while a program renamed only by case leaves a
        // file of the old spelling that has to go (the caller deletes before it writes).
        // Case-insensitive and normalization-insensitive: macOS folds both when it names a file.
        internal static string Key(string name) => name.Normalize(NormalizationForm.FormC).ToUpperInvariant();

        // The stub's name, which is also its file name without the extension: namespaced stubs carry
        // the namespace, so two namespaces can hold one class name. Why the class comes first: Windows
        // reserves device names (`CON`, `NUL`) as the part of a file name before its first dot, and a
        // namespace is the author's to choose while the class name already is a file name of its own.
        internal static string FullName(Source source) => source.Namespace == null ? source.ClassName : source.ClassName + "." + source.Namespace;

        // A NUL cannot occur in a file path, so no real directory can be mistaken for the flat layout's marker.
        private const string FlatPrefix = "\0flat/";

        // The path under the generated folder of the file a plan key names. Why a folder per namespace
        // and not the namespace in the file name: UdonSharp requires a behaviour class to be named like
        // its file, so two namespaces holding one class name need two folders. The `ns.` prefix keeps the
        // folder clear of the Windows device names, which are reserved as the part before the first dot.
        internal static string PathOf(string key)
        {
            // The key of a flat-layout file (see KeyOfPath) names the file where it lies, at the top level.
            if (key.StartsWith(FlatPrefix, StringComparison.Ordinal)) return key.Substring(FlatPrefix.Length);
            if (key.IndexOf('/') >= 0) return key;
            var extension = Path.GetExtension(key);
            var stem = Path.GetFileNameWithoutExtension(key);
            var dot = stem.IndexOf('.');
            return dot < 0 ? key : "ns." + stem.Substring(dot + 1) + "/" + stem.Substring(0, dot) + extension;
        }

        // The plan key of a file found under the generated folder, the inverse of PathOf; a file outside
        // that layout keeps its path, so it is never taken for a stub of a program. A top-level file whose
        // name holds a dot is a namespaced stub of the earlier flat layout: it gets a key of its own, so the plan
        // deletes it instead of taking it for the stub that now lives in the namespace's folder.
        internal static string KeyOfPath(string relative)
        {
            var slash = relative.IndexOf('/');
            if (slash < 0) return Path.GetExtension(relative) == ".cs" && Path.GetFileNameWithoutExtension(relative).IndexOf('.') >= 0 ? FlatPrefix + relative : relative;
            if (!relative.StartsWith("ns.", StringComparison.Ordinal) || relative.IndexOf('/', slash + 1) >= 0) return relative;
            return Path.GetFileNameWithoutExtension(relative) + "." + relative.Substring(3, slash - 3) + Path.GetExtension(relative);
        }

        private sealed class Declaration
        {
            public string Type, Namespace, Key;
            public Source Source;
        }

        internal static Result Plan(IEnumerable<Source> sources, IDictionary<string, string> existing)
        {
            var result = new Result();
            var wanted = new Dictionary<string, Source>(StringComparer.Ordinal);
            var clashing = new HashSet<string>(StringComparer.Ordinal);
            var kept = new HashSet<string>(StringComparer.Ordinal);
            foreach (var source in sources)
            {
                if (source.Invalid)
                {
                    // Its namespace is unknown, so every stub of that class name stays, in any namespace.
                    foreach (var held in existing.Keys)
                    {
                        var name = Key(Path.GetFileNameWithoutExtension(held));
                        if (name != Key(source.ClassName) && !name.StartsWith(Key(source.ClassName) + ".", StringComparison.Ordinal)) continue;
                        kept.Add(held);
                        result.TasmByClass[Path.GetFileNameWithoutExtension(held)] = source.TasmPath;
                    }
                    kept.Add(source.ClassName + ".cs");
                    result.TasmByClass[source.ClassName] = source.TasmPath;
                }
                if (source.TypeId == null || source.Invalid || source.Derived) continue;
                Source first;
                if (wanted.TryGetValue(Key(FullName(source)), out first))
                {
                    result.Errors.Add("Programs " + first.TasmPath + " and " + source.TasmPath + " both define class " + FullName(source) + "; no stub is written for it.");
                    clashing.Add(Key(FullName(source)));
                }
                else wanted[Key(FullName(source))] = source;
            }
            // A companion script beside the program declares the global class of that name whatever
            // namespace the program now declares, so it reserves that global name too.
            foreach (var source in sources)
            {
                Source global;
                if (source.Invalid || source.TypeId == null || !source.HasCompanionStub || source.Namespace == null) continue;
                if (!wanted.TryGetValue(Key(source.ClassName), out global)) continue;
                result.Errors.Add("Program " + global.TasmPath + " defines class " + source.ClassName + ", which a script beside " + source.TasmPath + " already declares; no stub is written for it.");
                clashing.Add(Key(source.ClassName));
            }
            // C# gives namespaces and types one declaration space: a type `A` and a namespace `A` or
            // `A.B` cannot both exist, so neither stub is written when one program's type name is a
            // prefix of another's namespace. A stub kept for a program that does not load still
            // declares its type and namespace, which its file name `<Class>[.<Namespace>].cs` says.
            var declared = new List<Declaration>();
            foreach (var entry in wanted)
            {
                var source = entry.Value;
                var spaced = source.Namespace != null && !source.HasCompanionStub;
                // A program with a companion script emits no stub, only the companion's global type.
                declared.Add(new Declaration { Type = spaced ? source.Namespace + "." + source.ClassName : source.ClassName, Namespace = spaced ? source.Namespace : null, Source = source, Key = entry.Key });
            }
            foreach (var source in sources)
            {
                if (!source.Invalid) continue;
                foreach (var entry in existing)
                {
                    // Only a generated stub is known to declare what its file name says.
                    if (!entry.Value.StartsWith(TASMStubGenerator.Marker, StringComparison.Ordinal)) continue;
                    var stem = Path.GetFileNameWithoutExtension(entry.Key);
                    if (Key(stem) != Key(source.ClassName) && !Key(stem).StartsWith(Key(source.ClassName) + ".", StringComparison.Ordinal)) continue;
                    var dot = stem.IndexOf('.');
                    var space = dot < 0 ? null : stem.Substring(dot + 1);
                    declared.Add(new Declaration { Type = space == null ? stem : space + "." + stem.Substring(0, dot), Namespace = space, Source = source });
                }
            }
            foreach (var inside in declared)
            {
                if (inside.Namespace == null) continue;
                for (var end = inside.Namespace.IndexOf('.'); ; end = inside.Namespace.IndexOf('.', end + 1))
                {
                    var prefix = end < 0 ? inside.Namespace : inside.Namespace.Substring(0, end);
                    foreach (var type in declared)
                    {
                        if (type.Type != prefix) continue;
                        result.Errors.Add("Program " + type.Source.TasmPath + " defines type " + prefix + ", which is also a namespace of " + inside.Source.TasmPath + "; no stub is written for either.");
                        if (type.Key != null) clashing.Add(type.Key);
                        if (inside.Key != null) clashing.Add(inside.Key);
                    }
                    if (end < 0) break;
                }
            }
            foreach (var entry in wanted)
            {
                var source = entry.Value;
                if (clashing.Contains(entry.Key))
                {
                    // The collision is reported, but a stub already there stays: deleting it would
                    // give its script a new guid when the collision is resolved.
                    foreach (var held in existing.Keys)
                        if (Key(Path.GetFileNameWithoutExtension(held)) == entry.Key) kept.Add(held);
                    continue;
                }
                // Why not for a namespaced program: the script beside it is `<Class>.<Namespace>.cs`, and UdonSharp
                // needs a behaviour's file named like its class.
                if (source.HasCompanionStub && source.Namespace == null && source.CompanionText != null && source.CompanionText.StartsWith(TASMStubGenerator.Marker, StringComparison.Ordinal))
                {
                    // Why not rewritten in place: the file belongs to the package that ships it, which may be read-only.
                    var shipped = TASMStubGenerator.Render(source.ClassName, source.TypeId, source.SyncMode);
                    // Why not compared byte for byte: the line endings are the checkout's (git on Windows may write CRLF).
                    if (shipped == null)
                        result.Errors.Add(source.TasmPath + " cannot be checked against the stub beside it: " + TASMStubGenerator.WhyNoStub(source.ClassName, source.TypeId, null));
                    else if (shipped != source.CompanionText.Replace("\r\n", "\n"))
                        result.Errors.Add("The stub beside " + source.TasmPath + " does not match the program; replace it with the stub the importer generates for the program in another project, one where no script is beside it.");
                    continue;
                }
                if (source.HasCompanionStub)
                {
                    result.Errors.Add(source.TasmPath + " has a script beside it that is not a stub the importer can use (only a generated stub of a program without a namespace is), so no stub is written for it; rename one of them.");
                    continue;
                }
                var omitted = new List<string>();
                var text = TASMStubGenerator.Render(source.ClassName, source.TypeId, source.SyncMode, source.Namespace, omitted);
                if (text == null)
                {
                    result.Errors.Add(source.TasmPath + " gets no stub: " + TASMStubGenerator.WhyNoStub(source.ClassName, source.TypeId, source.Namespace));
                    continue;
                }
                var file = FullName(source) + ".cs";
                kept.Add(file);
                string current;
                existing.TryGetValue(file, out current);
                var foreign = false;
                // A file of another spelling is the same file on a case-insensitive file system.
                foreach (var held in existing)
                    if (Key(held.Key) == Key(file) && !held.Value.StartsWith(TASMStubGenerator.Marker, StringComparison.Ordinal))
                        foreign = true;
                if (foreign)
                {
                    result.Errors.Add(file + " exists in the generated folder and was not generated by typeudon; no stub is written for " + FullName(source) + ".");
                    continue;
                }
                result.TasmByClass[FullName(source)] = source.TasmPath;
                if (current == text) continue;
                result.Write[file] = text;
                if (omitted.Count > 0) result.LeftOut.Add(source.TasmPath + ": " + string.Join(", ", omitted));
            }
            foreach (var entry in existing)
                if (entry.Value.StartsWith(TASMStubGenerator.Marker, StringComparison.Ordinal) && !kept.Contains(entry.Key))
                    result.Delete.Add(entry.Key);
            return result;
        }
    }
}
