using System;

namespace jp.ootr.TASM.Editor
{
    // Newtonsoft's reader also accepts comments, trailing commas, single-quoted and unquoted names,
    // NaN and unescaped control characters, none of which RFC 8259 JSON allows.
    // A document is checked against that grammar once, here, before it is read, so the importer
    // accepts RFC 8259 JSON only.
    internal static class StrictJson
    {
        // Newtonsoft limits the depth that matters (MaxDepth); this only keeps the check itself
        // from recursing without bound.
        private const int MaximumDepth = 64;

        internal static void Validate(string text)
        {
            var position = 0;
            SkipWhitespace(text, ref position);
            Value(text, ref position, 0);
            SkipWhitespace(text, ref position);
            if (position != text.Length) throw Error(text, position, "trailing content");
        }

        private static FormatException Error(string text, int position, string reason)
        {
            var found = position < text.Length ? "'" + text[position] + "'" : "the end";
            return new FormatException("TASM is not strict JSON: " + reason + " at offset " + position + " (" + found + ").");
        }

        private static void SkipWhitespace(string text, ref int position)
        {
            while (position < text.Length && (text[position] == ' ' || text[position] == '\t' || text[position] == '\n' || text[position] == '\r'))
                position++;
        }

        private static void Value(string text, ref int position, int depth)
        {
            if (depth > MaximumDepth) throw Error(text, position, "nesting is too deep");
            if (position >= text.Length) throw Error(text, position, "a value is missing");
            switch (text[position])
            {
                case '{': Members(text, ref position, depth); return;
                case '[': Elements(text, ref position, depth); return;
                case '"': String(text, ref position); return;
                case 't': Literal(text, ref position, "true"); return;
                case 'f': Literal(text, ref position, "false"); return;
                case 'n': Literal(text, ref position, "null"); return;
                default: Number(text, ref position); return;
            }
        }

        private static void Literal(string text, ref int position, string word)
        {
            if (string.CompareOrdinal(text, position, word, 0, word.Length) != 0) throw Error(text, position, "unknown literal");
            position += word.Length;
        }

        private static void Members(string text, ref int position, int depth)
        {
            position++;
            SkipWhitespace(text, ref position);
            if (position < text.Length && text[position] == '}') { position++; return; }
            while (true)
            {
                SkipWhitespace(text, ref position);
                if (position >= text.Length || text[position] != '"') throw Error(text, position, "a member name must be a double-quoted string");
                String(text, ref position);
                SkipWhitespace(text, ref position);
                if (position >= text.Length || text[position] != ':') throw Error(text, position, "':' is missing");
                position++;
                SkipWhitespace(text, ref position);
                Value(text, ref position, depth + 1);
                SkipWhitespace(text, ref position);
                if (position >= text.Length) throw Error(text, position, "'}' is missing");
                if (text[position] == ',') { position++; continue; }
                if (text[position] == '}') { position++; return; }
                throw Error(text, position, "expected ',' or '}'");
            }
        }

        private static void Elements(string text, ref int position, int depth)
        {
            position++;
            SkipWhitespace(text, ref position);
            if (position < text.Length && text[position] == ']') { position++; return; }
            while (true)
            {
                SkipWhitespace(text, ref position);
                Value(text, ref position, depth + 1);
                SkipWhitespace(text, ref position);
                if (position >= text.Length) throw Error(text, position, "']' is missing");
                if (text[position] == ',') { position++; continue; }
                if (text[position] == ']') { position++; return; }
                throw Error(text, position, "expected ',' or ']'");
            }
        }

        private static void String(string text, ref int position)
        {
            position++;
            while (position < text.Length)
            {
                var c = text[position];
                if (c == '"') { position++; return; }
                if (c < 0x20) throw Error(text, position, "a control character must be escaped");
                if (c != '\\') { position++; continue; }
                position++;
                if (position >= text.Length) break;
                switch (text[position])
                {
                    case '"': case '\\': case '/': case 'b': case 'f': case 'n': case 'r': case 't':
                        position++;
                        break;
                    case 'u':
                        for (var i = 1; i <= 4; i++)
                            if (position + i >= text.Length || !Uri.IsHexDigit(text[position + i])) throw Error(text, position + i, "a \\u escape needs four hex digits");
                        position += 5;
                        break;
                    default:
                        throw Error(text, position, "unknown escape");
                }
            }
            throw Error(text, position, "a string is not terminated");
        }

        private static void Number(string text, ref int position)
        {
            if (position < text.Length && text[position] == '-') position++;
            if (position >= text.Length) throw Error(text, position, "a number is incomplete");
            if (text[position] == '0') position++;
            else if (text[position] >= '1' && text[position] <= '9') Digits(text, ref position);
            else throw Error(text, position, "not a JSON value");
            if (position < text.Length && text[position] == '.')
            {
                position++;
                if (position >= text.Length || !IsDigit(text[position])) throw Error(text, position, "a fraction needs digits");
                Digits(text, ref position);
            }
            if (position < text.Length && (text[position] == 'e' || text[position] == 'E'))
            {
                position++;
                if (position < text.Length && (text[position] == '+' || text[position] == '-')) position++;
                if (position >= text.Length || !IsDigit(text[position])) throw Error(text, position, "an exponent needs digits");
                Digits(text, ref position);
            }
        }

        private static bool IsDigit(char c) { return c >= '0' && c <= '9'; }

        private static void Digits(string text, ref int position)
        {
            while (position < text.Length && IsDigit(text[position])) position++;
        }
    }
}
