using System;
using System.Collections.Generic;
using System.Reflection;
using VRC.Udon.Common;
using VRC.Udon.Common.Interfaces;
using VRC.Udon.Editor;
using VRC.Udon.UAssembly.Assembler;
using VRC.Udon.UAssembly.Interfaces;

namespace jp.ootr.TASM.Editor
{
    // Follows UdonSharp's CompilerUdonInterface.Assemble (MIT, revision aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c,
    // Packages/com.vrchat.UdonSharp/Editor/Compiler/Udon/CompilerUdonInterface.cs and
    // Compiler/UdonSharpHeapFactory.cs): a UAssemblyAssembler built from an IUdonHeapFactory whose UdonHeap(uint)
    // capacity the caller chooses. UdonSharp's comment there gives the size as "the symbol count + the unique extern
    // string count"; the same count is taken from the assembly text here. UdonSharp catches nothing around the call,
    // and neither does this importer: a program the assembler cannot hold fails with the assembler's own exception.
    internal static class UdonProgramAssembler
    {
        internal static IUdonProgram Assemble(string assembly)
        {
            return new UAssemblyAssembler(new SizedHeapFactory(HeapCapacity(assembly)), TypeResolver()).Assemble(assembly);
        }

        // `assembly` with `declaration` as the first line of its data section.
        internal static string WithData(string assembly, string declaration)
        {
            var start = assembly.IndexOf(".data_start", StringComparison.Ordinal);
            var end = start < 0 ? -1 : assembly.IndexOf('\n', start);
            if (end < 0) throw new FormatException("TASM assembly has no data section.");
            return assembly.Insert(end + 1, "    " + declaration + "\n");
        }

        // The type a `%Type` name of the data section stands for, or null when no loaded type has that name.
        internal static Type TypeNamed(string typeString) => TypeResolver().GetTypeFromTypeString(typeString);

        // Why not UdonSharp's way of getting a resolver (a private field of UdonEditorInterface, read by reflection): that
        // has no place in a published importer. Udon type names are the .NET full name without dots or plus signs, with
        // `Array` appended for arrays, and the importer already finds enums by that spelling (TASMDocument).
        private static IUAssemblyTypeResolver TypeResolver() => new NameResolver();

        // Why a shared table that drops ambiguous names and editor assemblies: a program runs in the client, where
        // editor types do not exist, and the order of AppDomain.GetAssemblies() is not fixed, so a name two loaded types
        // share would resolve differently from one run to the next. An unresolved name fails the import instead.
        private static Dictionary<string, Type> publicTypes;

        internal static bool IsEditorAssembly(Assembly assembly)
        {
            var name = assembly.GetName().Name;
            return name.StartsWith("UnityEditor", StringComparison.Ordinal)
                || name.EndsWith(".Editor", StringComparison.Ordinal)
                || name.EndsWith("-Editor", StringComparison.Ordinal)
                || name.EndsWith("-Editor-firstpass", StringComparison.Ordinal);
        }

        internal static Dictionary<string, Type> PublicTypes()
        {
            if (publicTypes != null) return publicTypes;
            var found = new Dictionary<string, Type>(StringComparer.Ordinal);
            var ambiguous = new HashSet<string>(StringComparer.Ordinal);
            foreach (var assembly in AppDomain.CurrentDomain.GetAssemblies())
            {
                if (IsEditorAssembly(assembly)) continue;
                Type[] types;
                try { types = assembly.GetTypes(); }
                catch (ReflectionTypeLoadException exception) { types = exception.Types; }
                foreach (var candidate in types)
                {
                    if (candidate == null || !candidate.IsVisible || candidate.FullName == null) continue;
                    var key = candidate.FullName.Replace(".", "").Replace("+", "");
                    if (found.TryGetValue(key, out var first) && first != candidate) ambiguous.Add(key);
                    else found[key] = candidate;
                }
            }
            foreach (var key in ambiguous) found.Remove(key);
            return publicTypes = found;
        }

        private sealed class NameResolver : IUAssemblyTypeResolver
        {
            public Type GetTypeFromTypeString(string typeString)
            {
                var table = PublicTypes();
                var name = typeString.StartsWith("%", StringComparison.Ordinal) ? typeString.Substring(1) : typeString;
                var dimensions = 0;
                while (name.EndsWith("Array", StringComparison.Ordinal) && !table.ContainsKey(name))
                {
                    name = name.Substring(0, name.Length - 5);
                    dimensions++;
                }
                if (!table.TryGetValue(name, out var type)) return null;
                for (var i = 0; i < dimensions; i++) type = type.MakeArrayType();
                return type;
            }
        }

        // The type of every symbol the data section declares (`name: %Type, value`), without the `%`.
        internal static Dictionary<string, string> DeclaredTypes(string assembly)
        {
            var types = new Dictionary<string, string>(StringComparer.Ordinal);
            var inData = false;
            foreach (var raw in assembly.Split('\n'))
            {
                var line = raw.Trim();
                if (line.StartsWith(".data_start", StringComparison.Ordinal)) inData = true;
                else if (line.StartsWith(".data_end", StringComparison.Ordinal)) inData = false;
                else if (inData && line.Length > 0 && line[0] != '.' && line[0] != '#')
                {
                    var colon = line.IndexOf(':');
                    var percent = line.IndexOf('%', colon + 1);
                    var comma = line.IndexOf(',', colon + 1);
                    if (colon <= 0 || percent < 0 || comma < percent) continue;
                    var name = line.Substring(0, colon).Trim();
                    if (!types.TryAdd(name, line.Substring(percent + 1, comma - percent - 1).Trim()))
                        throw new FormatException("TASM data symbol declared twice: " + name);
                }
            }
            return types;
        }

        // The data section declares one symbol per `name: %Type, value` line; every distinct string operand of an
        // EXTERN instruction is held on the heap as well.
        internal static uint HeapCapacity(string assembly)
        {
            var symbols = 0u;
            var externs = new HashSet<string>(StringComparer.Ordinal);
            var inData = false;
            foreach (var raw in assembly.Split('\n'))
            {
                var line = raw.Trim();
                if (line.StartsWith(".data_start", StringComparison.Ordinal)) inData = true;
                else if (line.StartsWith(".data_end", StringComparison.Ordinal)) inData = false;
                else if (inData)
                {
                    if (line.Length > 0 && line[0] != '.' && line[0] != '#' && line.Contains(":")) symbols++;
                }
                else if (line.StartsWith("EXTERN,", StringComparison.Ordinal))
                {
                    var open = line.IndexOf('"');
                    var close = line.LastIndexOf('"');
                    if (open >= 0 && close > open) externs.Add(line.Substring(open + 1, close - open - 1));
                }
            }
            return symbols + (uint)externs.Count;
        }

        private sealed class SizedHeapFactory : IUdonHeapFactory
        {
            private readonly uint capacity;

            internal SizedHeapFactory(uint capacity)
            {
                this.capacity = capacity;
            }

            public IUdonHeap ConstructUdonHeap() => new UdonHeap(capacity);

            public IUdonHeap ConstructUdonHeap(uint heapSize) => new UdonHeap(capacity);
        }
    }
}
