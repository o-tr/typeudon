using System;
using System.Collections.Generic;
using System.Text;

namespace jp.ootr.TASM.Editor
{
    // Why not Newtonsoft: its reader replaces an unpaired UTF-16 surrogate escape with U+FFFD, so a
    // String heap initializer such as "\uD800" would load as a different string. StrictJson has
    // already checked the grammar of the document, so this walks it only far enough to decode the
    // "value" of each entry of the top-level "heap" list one UTF-16 code unit at a time.
    internal sealed class HeapValueReader
    {
        private readonly string text;
        private int position;

        private HeapValueReader(string json) { text = json; }

        internal static List<string> Read(string json)
        {
            var reader = new HeapValueReader(json);
            var values = new List<string>();
            reader.Document(values, new List<List<string>>());
            return values;
        }

        // The "values" strings of each entry of the top-level "choices" list, in document order.
        internal static List<List<string>> ReadChoices(string json)
        {
            var reader = new HeapValueReader(json);
            var choices = new List<List<string>>();
            reader.Document(new List<string>(), choices);
            return choices;
        }

        private static FormatException Invalid(string reason) { return new FormatException("Invalid TASM heap: " + reason + "."); }

        private void SkipWhitespace()
        {
            while (position < text.Length && (text[position] == ' ' || text[position] == '\t' || text[position] == '\n' || text[position] == '\r')) position++;
        }

        private bool Accept(char expected)
        {
            SkipWhitespace();
            if (position >= text.Length || text[position] != expected) return false;
            position++;
            return true;
        }

        private void Expect(char expected)
        {
            if (!Accept(expected)) throw Invalid("expected '" + expected + "'");
        }

        private void Document(List<string> values, List<List<string>> choices)
        {
            Expect('{');
            if (Accept('}')) return;
            do
            {
                var key = String();
                Expect(':');
                if (key == "heap") Heap(values);
                else if (key == "choices") Choices(choices);
                else Skip();
            } while (Accept(','));
            Expect('}');
        }

        private void Choices(List<List<string>> choices)
        {
            Expect('[');
            if (Accept(']')) return;
            do
            {
                var entry = new List<string>();
                Expect('{');
                if (!Accept('}'))
                {
                    do
                    {
                        var key = String();
                        Expect(':');
                        if (key == "values")
                        {
                            Expect('[');
                            if (!Accept(']'))
                            {
                                do entry.Add(String()); while (Accept(','));
                                Expect(']');
                            }
                        }
                        else Skip();
                    } while (Accept(','));
                    Expect('}');
                }
                choices.Add(entry);
            } while (Accept(','));
            Expect(']');
        }

        private void Heap(List<string> values)
        {
            Expect('[');
            if (Accept(']')) return;
            do
            {
                Expect('{');
                string value = null;
                if (!Accept('}'))
                {
                    do
                    {
                        var key = String();
                        Expect(':');
                        if (key == "value" && PeekString()) value = String();
                        else Skip();
                    } while (Accept(','));
                    Expect('}');
                }
                values.Add(value);
            } while (Accept(','));
            Expect(']');
        }

        private bool PeekString()
        {
            SkipWhitespace();
            return position < text.Length && text[position] == '"';
        }

        // Skips one value of any kind. Strings are walked escape by escape so a quote inside one
        // does not end it; everything else is skipped by bracket depth.
        private void Skip()
        {
            SkipWhitespace();
            if (position >= text.Length) throw Invalid("unexpected end");
            if (text[position] == '"') { String(); return; }
            if (text[position] == '{' || text[position] == '[')
            {
                int depth = 0;
                do
                {
                    char c = text[position];
                    if (c == '"') { String(); continue; }
                    if (c == '{' || c == '[') depth++;
                    else if (c == '}' || c == ']') depth--;
                    position++;
                } while (depth > 0 && position < text.Length);
                if (depth != 0) throw Invalid("unterminated value");
                return;
            }
            while (position < text.Length && text[position] != ',' && text[position] != '}' && text[position] != ']') position++;
        }

        private string String()
        {
            SkipWhitespace();
            if (position >= text.Length || text[position] != '"') throw Invalid("expected a string");
            position++;
            var value = new StringBuilder();
            while (position < text.Length)
            {
                char c = text[position++];
                if (c == '"') return value.ToString();
                if (c != '\\') { value.Append(c); continue; }
                if (position >= text.Length) break;
                c = text[position++];
                switch (c)
                {
                    case '"': case '\\': case '/': value.Append(c); break;
                    case 'b': value.Append('\b'); break;
                    case 'f': value.Append('\f'); break;
                    case 'n': value.Append('\n'); break;
                    case 'r': value.Append('\r'); break;
                    case 't': value.Append('\t'); break;
                    case 'u':
                        if (position + 4 > text.Length) throw Invalid("truncated \\u escape");
                        value.Append((char)Convert.ToInt32(text.Substring(position, 4), 16));
                        position += 4;
                        break;
                    default: throw Invalid("unknown escape");
                }
            }
            throw Invalid("unterminated string");
        }
    }
}
