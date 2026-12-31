using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using Newtonsoft.Json;
using Newtonsoft.Json.Linq;
using VRC.SDK3.Data;
using VRC.Udon;
using VRC.Udon.Common.Interfaces;

namespace jp.ootr.TASM.Editor
{
    internal sealed class TASMDocument
    {
        internal const int MaximumCharacters = 256 * 1024 * 1024;
        internal string Assembly;
        internal bool SubBehaviour;
        internal string BehaviourSyncMode;
        // The C# namespace of the generated stub, or null when the program declares none.
        internal string BehaviourNamespace;
        // The class this program is a variant of (a constructor-argument sub-behaviour), or null.
        internal string Specializes;
        // The exported variable the importer fills with the behaviour that owns this program (`@Owner`), or null.
        internal string Owner;
        // The type id prefix (`identity#Class(`) of the class the owner field is typed as.
        internal string OwnerTypeId;
        // The behaviour each listed Inspector field holds, by the type id prefix it needs, and the calls this
        // program makes of behaviours of a prefix. A build checks what is wired against both.
        // A field of an interface is listed once more for each interface that one extends.
        internal readonly List<KeyValuePair<string, string>> References = new List<KeyValuePair<string, string>>();
        internal readonly List<BehaviourCall> Calls = new List<BehaviourCall>();
        internal sealed class BehaviourCall
        {
            internal string Target, Method;
            internal List<string> Accepted;
        }
        // The `__typeudon_type_id` string the program starts with, or null when it has none.
        internal string TypeId;
        private readonly List<Initializer> initializers = new List<Initializer>();
        private sealed class Initializer
        {
            internal string Symbol;
            internal Type Type;
            internal string TypeName;
            internal object Value;
        }

        internal static TASMDocument Parse(string source)
        {
            if (string.IsNullOrWhiteSpace(source) || source.Length > MaximumCharacters)
                throw new FormatException("TASM source is empty or exceeds 256 Mi characters.");
            var document = new TASMDocument();
            // Unity reads the file as text, so a leading BOM is consumed here. Line endings are normalized to LF
            // before anything else reads the text: git with core.autocrlf (the Windows default) checks a committed
            // .tasm out with CRLF, and a fresh clone would otherwise refuse every program.
            if (source[0] == '\uFEFF') source = source.Substring(1);
            source = source.Replace("\r\n", "\n");
            string header;
            SplitFrontmatter(source, out header, out document.Assembly);
            document.SplitSourceMap();
            if (string.IsNullOrWhiteSpace(document.Assembly)) throw new FormatException("Empty TASM assembly.");
            StrictJson.Validate(header);
            JObject root;
            using (var reader = new JsonTextReader(new StringReader(header)) { DateParseHandling = DateParseHandling.None, MaxDepth = 8 })
            {
                root = JObject.Load(reader, new JsonLoadSettings { DuplicatePropertyNameHandling = DuplicatePropertyNameHandling.Error });
                if (reader.Read()) throw new FormatException("Trailing TASM JSON content.");
            }
            foreach (var property in root.Properties())
                if (property.Name != "schemaVersion" && property.Name != "heap" && property.Name != "behaviour" && property.Name != "children" && property.Name != "choices" && property.Name != "owner" && property.Name != "subBehaviour" && property.Name != "references" && property.Name != "calls")
                    throw new FormatException("Unknown TASM field: " + property.Name);
            if (root["schemaVersion"] == null) throw new FormatException("Missing TASM field: schemaVersion.");
            // Why the schema is the first thing named: a file from another compiler version is the usual cause of every other error.
            if (Text(root, "schemaVersion") != "tasm/v3")
                throw new FormatException("Unknown TASM schema '" + Text(root, "schemaVersion") + "'; this importer reads 'tasm/v3'. Recompile the program with the typeudon compiler version that matches this package.");
            if (root["heap"] == null) throw new FormatException("Missing TASM field: heap.");
            if (root["subBehaviour"] != null)
            {
                if (root["subBehaviour"].Type != JTokenType.Boolean || !(bool)root["subBehaviour"])
                    throw new FormatException("subBehaviour must be true when present.");
                document.SubBehaviour = true;
            }
            if (root["behaviour"] != null) document.ReadBehaviour(root["behaviour"]);
            if (root["owner"] != null) document.ReadOwner(root["owner"]);
            if (root["children"] != null) document.ReadChildren(root["children"]);
            if (document.Owner != null && document.Children.Exists(child => child.Field == document.Owner)) throw new FormatException("The TASM owner field " + document.Owner + " is also a child field.");
            if (root["choices"] != null) document.ReadChoices(root["choices"], HeapValueReader.ReadChoices(header));
            if (root["references"] != null) document.ReadReferences(root["references"]);
            if (root["calls"] != null) document.ReadCalls(root["calls"]);
            document.RejectSyncUnderModeNone();
            if (!(root["heap"] is JArray heap) || heap.Count > 1048576) throw new FormatException("Invalid TASM heap list: it must be an array of at most 1048576 entries.");
            var symbols = new HashSet<string>(StringComparer.Ordinal);
            // Newtonsoft turns an unpaired surrogate escape into U+FFFD, so the values come from a
            // reader that keeps every code unit; Text still checks that each one is a string.
            var values = HeapValueReader.Read(header);
            if (values.Count != heap.Count) throw new FormatException("Invalid TASM heap list: " + values.Count + " values read for " + heap.Count + " entries.");
            var index = 0;
            foreach (var token in heap)
            {
                if (!(token is JObject entry)) throw new FormatException("Invalid TASM heap entry " + index + ": it must be an object.");
                RequireFields(entry, "symbol", "type", "value");
                var symbol = Text(entry, "symbol");
                if (string.IsNullOrEmpty(symbol)) throw new FormatException("TASM heap entry " + index + " has an empty symbol.");
                if (!symbols.Add(symbol)) throw new FormatException("TASM heap symbol declared twice: " + symbol);
                Text(entry, "value");
                object value;
                try { value = Scalar(Text(entry, "type"), values[index++]); }
                // Why caught: the parse methods' own messages ("Input string was not in a correct format.") name no symbol.
                catch (Exception error) when (error is FormatException || error is OverflowException)
                {
                    throw new FormatException("TASM heap symbol " + symbol + " (" + Text(entry, "type") + ") has an invalid value: " + (error is OverflowException ? "out of range." : "it is not a valid " + Text(entry, "type") + " literal."));
                }
                document.initializers.Add(new Initializer { Symbol = symbol, Type = value is Type ? typeof(Type) : value.GetType(), TypeName = Text(entry, "type"), Value = value });
            }
            document.TypeId = document.initializers.Find(entry => entry.Symbol == "__typeudon_type_id")?.Value as string;
            // Why the type id is checked: the member decides that no stub is written, so a program that does not
            // declare the class it claims to be a variant of would lose the stub it needs.
            if (document.Specializes != null && (document.Specializes.Length == 0 || document.TypeId == null || document.TypeId.IndexOf("#" + document.Specializes + "(;", StringComparison.Ordinal) < 0))
                throw new FormatException("A TASM behaviour specializes a class the program does not declare.");
            foreach (var choice in document.Choices)
            {
                var initializer = document.initializers.Find(entry => entry.Symbol == choice.Key);
                if (initializer == null || !(initializer.Value is string initial) || !choice.Value.Contains(initial))
                    throw new FormatException("A TASM string choice field needs a string heap symbol that starts as one of its choices: " + choice.Key);
            }
            return document;
        }

        internal sealed class Section
        {
            internal readonly string Name, Source;
            internal readonly TASMDocument Document;
            internal Section(string name, string source)
            {
                Name = name;
                Source = source;
                Document = Parse(source);
                if (Document.SubBehaviour != (name.Length != 0))
                    throw new FormatException("A sub-behaviour must be held by a @SubBehaviour field, not attached as a root.");
            }
        }

        private static Section SectionOf(string name, string source)
        {
            try { return new Section(name, source); }
            catch (Exception error) when (error is FormatException || error is OverflowException)
            {
                throw new FormatException((name.Length == 0 ? "In the root program: " : "In the embedded program " + name + ": ") + error.Message);
            }
        }

        // The root is unnamed. Child sections are scoped to this file, never to its directory.
        internal static List<Section> ParseBundle(string source)
        {
            if (string.IsNullOrWhiteSpace(source) || source.Length > MaximumCharacters)
                throw new FormatException("TASM source is empty or exceeds 256 Mi characters.");
            if (source[0] == '\uFEFF') source = source.Substring(1);
            source = source.Replace("\r\n", "\n");
            const string fence = "--- program ";
            var sections = new List<Section>();
            var names = new HashSet<string>(StringComparer.Ordinal);
            var name = "";
            var start = 0;
            for (var line = 0; line < source.Length;)
            {
                var end = source.IndexOf('\n', line);
                if (end < 0) end = source.Length;
                if (end - line >= fence.Length && string.CompareOrdinal(source, line, fence, 0, fence.Length) == 0)
                {
                    var next = source.Substring(line + fence.Length, end - line - fence.Length);
                    if (next.Length == 0 || end == source.Length || !names.Add(next))
                        throw new FormatException("Invalid or duplicate child program name.");
                    foreach (var c in next)
                        if (char.IsWhiteSpace(c) || char.IsControl(c) || c == '/' || c == '\\' || c == '.' || c == ':')
                            throw new FormatException("Invalid child program name: " + next);
                    sections.Add(SectionOf(name, source.Substring(start, line - start)));
                    name = next;
                    start = end + 1;
                }
                line = end + 1;
            }
            sections.Add(SectionOf(name, source.Substring(start)));
            var byName = new Dictionary<string, Section>(StringComparer.Ordinal);
            foreach (var section in sections) byName.Add(section.Name, section);
            var depths = new Dictionary<string, int>(StringComparer.Ordinal);
            var active = new HashSet<string>(StringComparer.Ordinal);
            int Visit(string program)
            {
                if (depths.TryGetValue(program, out var known)) return known;
                if (!active.Add(program)) throw new FormatException("Cyclic @SubBehaviour program: " + program);
                if (active.Count > 9) throw new FormatException("Owned children nest deeper than 8 levels.");
                if (!byName.TryGetValue(program, out var section))
                    throw new FormatException("Missing embedded @SubBehaviour program: " + program);
                var depth = 0;
                foreach (var child in section.Document.Children)
                    depth = Math.Max(depth, 1 + Visit(child.Program));
                active.Remove(program);
                if (depth > 8) throw new FormatException("Owned children nest deeper than 8 levels.");
                depths.Add(program, depth);
                return depth;
            }
            Visit("");
            if (depths.Count != sections.Count)
                throw new FormatException("Root does not reach every embedded @SubBehaviour program.");
            return sections;
        }

        // The source map section the compiler may write after the UASM: the TypeScript place of the
        // EXTERN at each address. Each source name as the compiler wrote it, with its %XX escapes kept.
        // Why not decode them here: the name is shown as written, and a byte that is not UTF-8
        // would not survive decoding into a string.
        internal readonly List<string> Sources = new List<string>();
        internal readonly Dictionary<uint, SourceSite> Sites = new Dictionary<uint, SourceSite>();
        internal struct SourceSite
        {
            internal int Source, Line, Column;
        }

        private const string SourceMapFence = "--- sourceMap";

        // Why not hand the section to the assembler: it is not UASM, and the assembler refuses
        // every line it does not know.
        private void SplitSourceMap()
        {
            const string opening = ".code_end\n" + SourceMapFence + "\n";
            var at = Assembly.IndexOf("\n" + SourceMapFence + "\n", StringComparison.Ordinal);
            if (at < 0)
            {
                if (Assembly.StartsWith(SourceMapFence + "\n", StringComparison.Ordinal))
                    throw new FormatException("A TASM source map section must follow .code_end.");
                return;
            }
            var start = at + 1 - ".code_end\n".Length;
            if (start < 0 || string.CompareOrdinal(Assembly, start, opening, 0, opening.Length) != 0
                || (start > 0 && Assembly[start - 1] != '\n'))
                throw new FormatException("A TASM source map section must follow .code_end.");
            var section = Assembly.Substring(at + 1 + SourceMapFence.Length + 1);
            Assembly = Assembly.Substring(0, at + 1);
            if (section.Length == 0 || section[section.Length - 1] != '\n')
                throw new FormatException("A TASM source map section must end with a line break.");
            var lines = section.Substring(0, section.Length - 1).Split('\n');
            var index = 0;
            for (; index < lines.Length && lines[index].StartsWith("source ", StringComparison.Ordinal); index++)
            {
                var line = lines[index];
                var space = line.IndexOf(' ', "source ".Length);
                if (space < 0 || line.Substring("source ".Length, space - "source ".Length) != Sources.Count.ToString(CultureInfo.InvariantCulture)
                    || space + 1 == line.Length || line.IndexOf('\r') >= 0)
                    throw new FormatException("Invalid TASM source map source line: " + line);
                Sources.Add(line.Substring(space + 1));
            }
            if (Sources.Count == 0 || index == lines.Length)
                throw new FormatException("A TASM source map section needs a source and a site.");
            long previous = -1;
            for (; index < lines.Length; index++)
            {
                var line = lines[index];
                var fields = line.Split(' ');
                var place = fields.Length == 2 ? fields[1].Split(':') : null;
                if (place == null || place.Length != 3 || !Natural(fields[0], out var address) || address <= previous || address > uint.MaxValue
                    || !Natural(place[0], out var source) || source >= Sources.Count
                    || !Natural(place[1], out var lineNumber) || lineNumber == 0 || lineNumber > int.MaxValue
                    || !Natural(place[2], out var column) || column == 0 || column > int.MaxValue)
                    throw new FormatException("Invalid TASM source map site: " + line);
                previous = address;
                Sites.Add((uint)address, new SourceSite { Source = (int)source, Line = (int)lineNumber, Column = (int)column });
            }
        }

        // A decimal with no sign, leading zero or more than ten digits.
        private static bool Natural(string text, out long value)
        {
            value = 0;
            if (text.Length == 0 || text.Length > 10 || (text.Length > 1 && text[0] == '0')) return false;
            foreach (var c in text)
            {
                if (c < '0' || c > '9') return false;
                value = value * 10 + (c - '0');
            }
            return true;
        }

        // Why not accept a v1 JSON envelope or raw assembly: without a frontmatter header there is
        // no metadata to validate, so both are refused.
        private static void SplitFrontmatter(string source, out string header, out string body)
        {
            const string fence = "---";
            if (!source.StartsWith(fence + "\n", StringComparison.Ordinal))
                throw new FormatException("TASM input must start with a --- frontmatter fence (tasm/v3).");
            var lineStart = fence.Length + 1;
            while (lineStart < source.Length)
            {
                var lineEnd = source.IndexOf('\n', lineStart);
                if (lineEnd < 0) lineEnd = source.Length;
                if (lineEnd - lineStart == fence.Length && string.CompareOrdinal(source, lineStart, fence, 0, fence.Length) == 0)
                {
                    header = source.Substring(fence.Length + 1, lineStart - fence.Length - 1);
                    body = lineEnd + 1 <= source.Length ? source.Substring(lineEnd + 1) : "";
                    return;
                }
                lineStart = lineEnd + 1;
            }
            throw new FormatException("Missing closing TASM frontmatter fence.");
        }

        // The fields the compiler marked @SubBehaviour and the class of the program each is filled with.
        // Why only read here: creating the child components happens on the scene and prefab objects
        // that use this program, not while the program asset is imported.
        internal readonly List<OwnedChild> Children = new List<OwnedChild>();
        internal sealed class OwnedChild
        {
            internal string Field, Program;
        }

        private void ReadOwner(JToken value)
        {
            if (!(value is JObject entry)) throw new FormatException("Invalid TASM owner.");
            RequireFields(entry, "field", "typeId");
            Owner = Text(entry, "field");
            OwnerTypeId = Text(entry, "typeId");
            if (string.IsNullOrEmpty(Owner) || string.IsNullOrEmpty(OwnerTypeId)) throw new FormatException("Empty TASM owner field or type id.");
            // A whole prefix is `identity#Class(`: the closing parenthesis bounds the match against an ancestor segment.
            if (OwnerTypeId.IndexOf('#') < 0 || !OwnerTypeId.EndsWith("(", StringComparison.Ordinal)) throw new FormatException("The TASM owner type id is not a type id prefix.");
        }

        private void ReadReferences(JToken list)
        {
            if (!(list is JArray entries)) throw new FormatException("Invalid TASM references list.");
            foreach (var token in entries)
            {
                if (!(token is JObject entry)) throw new FormatException("Invalid TASM reference entry.");
                RequireFields(entry, "field", "typeId");
                var field = Text(entry, "field");
                var typeId = Text(entry, "typeId");
                var reference = new KeyValuePair<string, string>(field, typeId);
                if (string.IsNullOrEmpty(field) || string.IsNullOrEmpty(typeId) || References.Contains(reference))
                    throw new FormatException("Invalid TASM reference entry: " + field);
                References.Add(reference);
            }
        }

        private void ReadCalls(JToken list)
        {
            if (!(list is JArray entries)) throw new FormatException("Invalid TASM calls list.");
            foreach (var token in entries)
            {
                if (!(token is JObject entry)) throw new FormatException("Invalid TASM call entry.");
                RequireFields(entry, "target", "method", "accepted");
                if (!(entry["accepted"] is JArray accepted) || accepted.Count == 0
                    || !accepted.All(item => item.Type == JTokenType.String && ((string)item).Length != 0))
                    throw new FormatException("Invalid TASM call signatures.");
                var call = new BehaviourCall
                {
                    Target = Text(entry, "target"),
                    Method = Text(entry, "method"),
                    Accepted = accepted.Values<string>().ToList(),
                };
                if (string.IsNullOrEmpty(call.Target) || string.IsNullOrEmpty(call.Method)
                    || !TASMAbiContract.ValidRequirements(call.Accepted))
                    throw new FormatException("Invalid TASM call entry.");
                Calls.Add(call);
            }
        }

        private void ReadChildren(JToken list)
        {
            if (!(list is JArray entries) || entries.Count == 0) throw new FormatException("Invalid TASM children list.");
            var fields = new HashSet<string>(StringComparer.Ordinal);
            foreach (var token in entries)
            {
                if (!(token is JObject entry)) throw new FormatException("Invalid TASM child entry.");
                RequireFields(entry, "field", "program");
                var field = Text(entry, "field");
                var program = Text(entry, "program");
                if (string.IsNullOrEmpty(field) || string.IsNullOrEmpty(program) || !fields.Add(field))
                    throw new FormatException("Empty or duplicate TASM child field or program.");
                Children.Add(new OwnedChild { Field = field, Program = program });
            }
        }

        // The serialized string fields whose type is a union of string literals, and the literals. The
        // Inspector draws a plain text box for an exported string, so the build validation holds the
        // stored value to this list instead.
        internal readonly Dictionary<string, HashSet<string>> Choices = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);

        private void ReadChoices(JToken list, List<List<string>> exactValues)
        {
            if (!(list is JArray entries) || entries.Count == 0 || exactValues.Count != entries.Count)
                throw new FormatException("Invalid TASM choices list.");
            var position = 0;
            foreach (var token in entries)
            {
                // Why not read the values from the token: Newtonsoft turns an unpaired surrogate escape into U+FFFD.
                var exact = exactValues[position++];
                if (!(token is JObject entry)) throw new FormatException("Invalid TASM choices entry.");
                RequireFields(entry, "field", "values");
                var field = Text(entry, "field");
                if (string.IsNullOrEmpty(field) || Choices.ContainsKey(field))
                    throw new FormatException("Empty or duplicate TASM choices field.");
                if (!(entry["values"] is JArray values) || values.Count == 0)
                    throw new FormatException("Invalid TASM choices values.");
                var set = new HashSet<string>(StringComparer.Ordinal);
                if (exact.Count != values.Count) throw new FormatException("Invalid TASM choices values.");
                foreach (var value in values)
                    if (value.Type != JTokenType.String) throw new FormatException("TASM choices values must be strings.");
                foreach (var value in exact)
                    if (!set.Add(value)) throw new FormatException("TASM choices values must be distinct.");
                Choices.Add(field, set);
            }
        }

        private void ReadBehaviour(JToken value)
        {
            if (!(value is JObject entry)) throw new FormatException("Invalid TASM behaviour.");
            // Each member is optional, but an empty object declares nothing and is not written.
            var declared = 0;
            foreach (var property in entry.Properties())
            {
                if (property.Name != "syncMode" && property.Name != "namespace" && property.Name != "specializes") throw new FormatException("Unknown TASM field: " + property.Name);
                declared++;
            }
            if (declared == 0) throw new FormatException("Missing TASM field.");
            if (entry["syncMode"] != null)
            {
                var mode = Text(entry, "syncMode");
                if (mode != "None" && mode != "Continuous" && mode != "Manual")
                    throw new FormatException("Unknown TASM behaviour sync mode.");
                BehaviourSyncMode = mode;
            }
            if (entry["specializes"] != null) Specializes = Text(entry, "specializes");
            if (entry["namespace"] != null)
            {
                var name = Text(entry, "namespace");
                if (!TASMStubGenerator.IsNamespace(name)) throw new FormatException("Invalid TASM behaviour namespace.");
                BehaviourNamespace = name;
            }
        }

        // Why not leave this to the compiler: a hand-edited artifact reaches the importer without it.
        private void RejectSyncUnderModeNone()
        {
            if (BehaviourSyncMode != "None") return;
            using var assemblyReader = new StringReader(Assembly);
            string line;
            while ((line = assemblyReader.ReadLine()) != null)
            {
                var directive = line.TrimStart(' ', '\t');
                if (directive.StartsWith(".sync", StringComparison.Ordinal) && directive.Length > 5 && char.IsWhiteSpace(directive[5]))
                    throw new FormatException("A behaviour declared syncMode None cannot have a synced variable.");
            }
        }

        // The exported string variable the importer fills with the children it created.
        internal const string CreatedChildrenRecord = "__tasm_owned_children";

        internal void Apply(IUdonProgram program)
        {
            var initializersBySymbol = new Dictionary<string, Initializer>(StringComparer.Ordinal);
            foreach (var entry in initializers) initializersBySymbol.Add(entry.Symbol, entry);
            var exported = new HashSet<string>(program.SymbolTable.GetExportedSymbols(), StringComparer.Ordinal);
            // Why here and not in Parse: only the assembled program says which symbols are exported. Everything that
            // reads the type id (the parent evidence for `owner.typeId`, the stub plan, derived programs) reads the
            // exported variable, so an unexported one would leave them reading a slot the importer cannot see.
            if (TypeId != null && !exported.Contains("__typeudon_type_id"))
                throw new FormatException("The TASM type id must be an exported variable: __typeudon_type_id");
            // Why the declared types come from the assembly text: the data section is the only place the importer
            // knows a symbol's type from without asking the heap, and UdonSharp's compiler (MIT, revision
            // aecbdbb7fc52c6f53fec2f4d314f0c11ffddb40c) reads the heap only by address and value.
            var declared = UdonProgramAssembler.DeclaredTypes(Assembly);
            if (Owner != null)
            {
                if (!exported.Contains(Owner) || !declared.ContainsKey(Owner))
                    throw new FormatException("The TASM owner field must be an exported variable: " + Owner);
                if (declared[Owner] != "VRCUdonUdonBehaviour")
                    throw new FormatException("The TASM owner field must hold an UdonBehaviour: " + Owner);
            }
            // Why here and not where the plan is made: the program shape is known once the program is assembled, and the
            // owned-children plan reads the fields as they were checked here.
            if (Children.Count > 0 && (!exported.Contains(CreatedChildrenRecord)
                || !declared.TryGetValue(CreatedChildrenRecord, out var recordType)
                || recordType != "SystemString"))
                throw new FormatException("The TASM program lists children but does not export the string variable " + CreatedChildrenRecord + " that records them.");
            foreach (var child in Children)
            {
                if (!exported.Contains(child.Field) || !declared.ContainsKey(child.Field))
                    throw new FormatException("A TASM child field must be an exported variable: " + child.Field);
                if (declared[child.Field] != "VRCUdonUdonBehaviour")
                    throw new FormatException("A TASM child field must hold an UdonBehaviour: " + child.Field);
            }
            foreach (var choice in Choices)
                if (!exported.Contains(choice.Key))
                    throw new FormatException("A TASM string choice field must be an exported variable: " + choice.Key);
            var addresses = new uint[initializers.Count];
            for (int i = 0; i < initializers.Count; i++)
            {
                var entry = initializers[i];
                if (!declared.TryGetValue(entry.Symbol, out var declaredType))
                    throw new FormatException("Missing TASM heap symbol: " + entry.Symbol);
                if (declaredType != entry.TypeName)
                    throw new FormatException("TASM heap type mismatch: " + entry.Symbol);
                addresses[i] = program.SymbolTable.GetAddressFromSymbol(entry.Symbol);
            }
            for (int i = 0; i < initializers.Count; i++)
            {
                // Why a copy of an array: the document is applied to more than one program, which must not share it.
                var value = initializers[i].Value;
                program.Heap.SetHeapVariable(addresses[i], value is Array array ? array.Clone() : value, initializers[i].Type);
            }
        }

        private static void RequireFields(JObject value, params string[] names)
        {
            var fields = new HashSet<string>(names, StringComparer.Ordinal);
            foreach (var property in value.Properties())
                if (!fields.Remove(property.Name)) throw new FormatException("Unknown TASM field: " + property.Name);
            if (fields.Count != 0) throw new FormatException("Missing TASM field.");
        }

        private static string Text(JObject entry, string key)
        {
            if (entry[key]?.Type != JTokenType.String) throw new FormatException("TASM field must be a string: " + key);
            return (string)entry[key];
        }

        // An Udon enum type name is its CLR full name without dots or nesting marks, so the enums the SDK exposes are
        // found by that spelling (the shared table of UdonProgramAssembler) instead of a list kept here.
        private static Type EnumType(string name) =>
            UdonProgramAssembler.PublicTypes().TryGetValue(name, out var type) && type.IsEnum ? type : null;

        // A public enum or even an enum-valued property alone says nothing about unnamed codes.
        // Only measured round trips register a typed SDK getter and require its exact
        // constructor counterpart. An object overload must not authenticate the code domain.
        private static readonly HashSet<Type> MeasuredInt32Codes = new HashSet<Type>
        {
            MeasuredCode<DataToken, DataError>(token => token.Error),
        };

        private static Type MeasuredCode<TCarrier, TCode>(Func<TCarrier, TCode> _) where TCode : struct, Enum
        {
            var code = typeof(TCode);
            var constructor = typeof(TCarrier).GetConstructor(
                BindingFlags.Public | BindingFlags.Instance | BindingFlags.ExactBinding, null, new[] { code }, null);
            return constructor == null ? null : code;
        }

        private static object EnumConstant(string type, string value)
        {
            var enumType = EnumType(type);
            if (enumType == null) throw new FormatException("Unsupported TASM scalar type: " + type);
            return TASMInteger.ParseEnum(enumType, value, MeasuredInt32Codes.Contains(enumType));
        }

        // The comma-separated elements of an array initializer, each in the form of the scalar `type`.
        private static T[] Elements<T>(string type, string value)
        {
            var parts = value.Split(',');
            var result = new T[parts.Length];
            for (var index = 0; index < parts.Length; index++) result[index] = (T)Scalar(type, parts[index]);
            return result;
        }

        private static object Scalar(string type, string value)
        {
            var culture = CultureInfo.InvariantCulture;
            switch (type)
            {
                case "SystemString": return value;
                case "SystemDoubleArray": return Elements<double>("SystemDouble", value);
                case "SystemInt32Array": return Elements<int>("SystemInt32", value);
                case "SystemBooleanArray": return Elements<bool>("SystemBoolean", value);
                case "SystemBoolean":
                    if (value != "true" && value != "false") throw new FormatException("Invalid TASM boolean.");
                    return value == "true";
                case "SystemDouble":
                    var doubleBits = ulong.Parse(value, NumberStyles.AllowHexSpecifier, culture);
                    if (doubleBits.ToString("x16", culture) != value) throw new FormatException("Invalid TASM double bits.");
                    return BitConverter.Int64BitsToDouble(unchecked((long)doubleBits));
                case "SystemSingle":
                    var singleBits = uint.Parse(value, NumberStyles.AllowHexSpecifier, culture);
                    if (singleBits.ToString("x8", culture) != value) throw new FormatException("Invalid TASM single bits.");
                    return BitConverter.ToSingle(BitConverter.GetBytes(singleBits), 0);
                case "SystemType":
                    // Why not the shared table: it holds no array types, which Assembly.GetType spells with `[]`. Editor-only
                    // and non-visible types stay unknown, as a program cannot hold them at run time.
                    foreach (var assembly in AppDomain.CurrentDomain.GetAssemblies())
                    {
                        if (UdonProgramAssembler.IsEditorAssembly(assembly)) continue;
                        var runtimeType = assembly.GetType(value, false);
                        if (runtimeType != null && runtimeType.FullName == value && runtimeType.IsVisible) return runtimeType;
                    }
                    throw new FormatException("Unknown TASM type name: " + value);
                case "UnityEngineColor":
                    var channels = value.Split(',');
                    if (channels.Length != 4) throw new FormatException("Invalid TASM Color components.");
                    var color = new float[4];
                    for (var index = 0; index < 4; index++)
                    {
                        var bits = uint.Parse(channels[index], NumberStyles.AllowHexSpecifier, culture);
                        if (bits.ToString("x8", culture) != channels[index]) throw new FormatException("Invalid TASM Color component bits.");
                        color[index] = BitConverter.ToSingle(BitConverter.GetBytes(bits), 0);
                    }
                    return new UnityEngine.Color(color[0], color[1], color[2], color[3]);
                case "UnityEngineVector4":
                    var vector4Parts = value.Split(',');
                    if (vector4Parts.Length != 4) throw new FormatException("Invalid TASM Vector4 components.");
                    var vector4Values = new float[4];
                    for (var index = 0; index < 4; index++)
                    {
                        var bits = uint.Parse(vector4Parts[index], NumberStyles.AllowHexSpecifier, culture);
                        if (bits.ToString("x8", culture) != vector4Parts[index]) throw new FormatException("Invalid TASM Vector4 component bits.");
                        vector4Values[index] = BitConverter.ToSingle(BitConverter.GetBytes(bits), 0);
                    }
                    return new UnityEngine.Vector4(vector4Values[0], vector4Values[1], vector4Values[2], vector4Values[3]);
                case "UnityEngineQuaternion":
                    var quaternionParts = value.Split(',');
                    if (quaternionParts.Length != 4) throw new FormatException("Invalid TASM Quaternion components.");
                    var quaternionValues = new float[4];
                    for (var index = 0; index < 4; index++)
                    {
                        var bits = uint.Parse(quaternionParts[index], NumberStyles.AllowHexSpecifier, culture);
                        if (bits.ToString("x8", culture) != quaternionParts[index]) throw new FormatException("Invalid TASM Quaternion component bits.");
                        quaternionValues[index] = BitConverter.ToSingle(BitConverter.GetBytes(bits), 0);
                    }
                    return new UnityEngine.Quaternion(quaternionValues[0], quaternionValues[1], quaternionValues[2], quaternionValues[3]);
                case "UnityEngineVector2":
                    var planar = value.Split(',');
                    if (planar.Length != 2) throw new FormatException("Invalid TASM Vector2 components.");
                    var planarValues = new float[2];
                    for (var index = 0; index < 2; index++)
                    {
                        var bits = uint.Parse(planar[index], NumberStyles.AllowHexSpecifier, culture);
                        if (bits.ToString("x8", culture) != planar[index]) throw new FormatException("Invalid TASM Vector2 component bits.");
                        planarValues[index] = BitConverter.ToSingle(BitConverter.GetBytes(bits), 0);
                    }
                    return new UnityEngine.Vector2(planarValues[0], planarValues[1]);
                case "UnityEngineVector3":
                    var components = value.Split(',');
                    if (components.Length != 3) throw new FormatException("Invalid TASM Vector3 components.");
                    var vector = new float[3];
                    for (var index = 0; index < 3; index++)
                    {
                        var bits = uint.Parse(components[index], NumberStyles.AllowHexSpecifier, culture);
                        if (bits.ToString("x8", culture) != components[index]) throw new FormatException("Invalid TASM Vector3 component bits.");
                        vector[index] = BitConverter.ToSingle(BitConverter.GetBytes(bits), 0);
                    }
                    return new UnityEngine.Vector3(vector[0], vector[1], vector[2]);
                case "SystemByte": return TASMInteger.Parse(typeof(byte), value);
                case "SystemSByte": return TASMInteger.Parse(typeof(sbyte), value);
                case "SystemInt16": return TASMInteger.Parse(typeof(short), value);
                case "SystemUInt16": return TASMInteger.Parse(typeof(ushort), value);
                case "SystemInt32": return TASMInteger.Parse(typeof(int), value);
                case "SystemUInt32": return TASMInteger.Parse(typeof(uint), value);
                case "SystemInt64": return TASMInteger.Parse(typeof(long), value);
                case "SystemUInt64": return TASMInteger.Parse(typeof(ulong), value);
                case "SystemChar": return (char)(ushort)TASMInteger.Parse(typeof(ushort), value);
                default: return EnumConstant(type, value);
            }
        }
    }
}
