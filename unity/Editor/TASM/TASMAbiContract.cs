using System;
using System.Collections.Generic;
using System.Linq;

namespace jp.ootr.TASM.Editor
{
    // The same actual published type-id contract for build validation and the
    // optional wiring preflight. Result capabilities are not public methods.
    internal static class TASMAbiContract
    {
        private const string ResultToken = ";!array-result:";
        private const string ResultSection = "|!array-results(";
        private const string ResultEnd = ")\u001e";

        internal static bool IsA(string typeId, string prefix)
            => typeId != null && (prefix.StartsWith("&", StringComparison.Ordinal)
                ? typeId.IndexOf(prefix, StringComparison.Ordinal) >= 0
                : typeId.StartsWith(prefix, StringComparison.Ordinal)
                    || typeId.IndexOf("|" + prefix, StringComparison.Ordinal) >= 0);

        private static bool IsResult(string signature)
            => signature.StartsWith(ResultToken, StringComparison.Ordinal);

        internal static bool RequiresResult(IEnumerable<string> accepted)
            => accepted.Any(IsResult);

        private static bool ValidToken(string text, int start, int end)
        {
            if (end <= start + ResultToken.Length || (end - start - ResultToken.Length) % 2 != 0
                || string.CompareOrdinal(text, start, ResultToken, 0, ResultToken.Length) != 0)
                return false;
            for (var i = start + ResultToken.Length; i < end; i++)
            {
                var c = text[i];
                if (!(c >= '0' && c <= '9') && !(c >= 'a' && c <= 'f')) return false;
            }
            return true;
        }

        internal static bool ValidRequirements(IEnumerable<string> accepted)
            => !RequiresResult(accepted) || accepted.All(signature => IsResult(signature)
                && signature.EndsWith(";", StringComparison.Ordinal)
                && ValidToken(signature, 0, signature.Length - 1));

        // The reserved terminal section is the only place an exact result token
        // can advertise a guarantee. Text inside an ordinary record layout or
        // another token is not itself a capability.
        private static bool AcceptsResult(string typeId, string signature)
        {
            if (!typeId.EndsWith(ResultEnd, StringComparison.Ordinal)) return false;
            var start = typeId.LastIndexOf(ResultSection, StringComparison.Ordinal);
            var end = typeId.Length - ResultEnd.Length;
            if (start < 0) return false;
            var found = false;
            for (var at = start + ResultSection.Length; at < end;)
            {
                var stop = typeId.IndexOf(';', at + 1);
                if (stop < 0 || stop >= end || !ValidToken(typeId, at, stop)) return false;
                if (stop - at + 1 == signature.Length
                    && string.CompareOrdinal(typeId, at, signature, 0, signature.Length) == 0)
                    found = true;
                at = stop + 1;
            }
            return found;
        }

        internal static bool Accepts(string typeId, IEnumerable<string> accepted)
        {
            if (typeId == null || !ValidRequirements(accepted)) return false;
            return accepted.Any(signature => IsResult(signature)
                ? AcceptsResult(typeId, signature)
                : typeId.IndexOf(signature, StringComparison.Ordinal) >= 0);
        }
    }
}
