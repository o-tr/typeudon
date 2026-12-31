using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Newtonsoft.Json;
using Newtonsoft.Json.Linq;

namespace jp.ootr.TASM.Editor
{
    internal static class TASMAbiManifest
    {
        internal sealed class Call
        {
            internal string[] Fields, Accepted;
            internal string Prefix, Label, Source;
            internal bool OwnProgram, AllOwned;
        }

        private static string Text(JObject entry, string key, bool allowEmpty = false)
        {
            if (entry[key]?.Type != JTokenType.String) throw new FormatException("Invalid ABI manifest " + key);
            var value = (string)entry[key];
            if (!allowEmpty && string.IsNullOrEmpty(value)) throw new FormatException("Empty ABI manifest " + key);
            return value;
        }

        private static bool Flag(JObject entry, string key)
        {
            if (entry[key]?.Type != JTokenType.Boolean) throw new FormatException("Invalid ABI manifest " + key);
            return (bool)entry[key];
        }

        private static string[] Strings(JObject entry, string key)
        {
            if (!(entry[key] is JArray list) || list.Count == 0 ||
                list.Any(item => item.Type != JTokenType.String || string.IsNullOrEmpty((string)item)))
                throw new FormatException("Invalid ABI manifest " + key);
            return list.Values<string>().Distinct(StringComparer.Ordinal).ToArray();
        }

        internal static Dictionary<(string Hash, string Program), List<Call>> ReadCalls(string path)
        {
            JObject root;
            using (var reader = new JsonTextReader(File.OpenText(path)) { MaxDepth = 16, DateParseHandling = DateParseHandling.None })
            {
                root = JObject.Load(reader, new JsonLoadSettings { DuplicatePropertyNameHandling = DuplicatePropertyNameHandling.Error });
                if (reader.Read()) throw new FormatException("Trailing ABI manifest JSON");
            }
            // ABI evidence is keyed by the bytes and program actually imported below the
            // caller. This reader has no submitted source list and cannot certify batch
            // completeness. Both manifest versions may carry such partial evidence.
            var schema = Text(root, "schemaVersion");
            if ((schema != "typeudon-batch/v1" && schema != "typeudon-batch/v2") || !(root["outputs"] is JArray outputs))
                throw new FormatException("Expected a TypeUdon batch manifest");
            var result = new Dictionary<(string Hash, string Program), List<Call>>();
            foreach (var output in outputs)
            {
                if (!(output is JObject entry)) throw new FormatException("Invalid batch output");
                // Older manifests provide no evidence, not a promise that there are no calls.
                if (entry["abiCalls"] == null) continue;
                if (!(entry["abiCalls"] is JArray calls)) throw new FormatException("Invalid ABI calls");
                var hash = Text(entry, "tasmSha256");
                if (hash.Length != 64 || hash.Any(c => !(c >= '0' && c <= '9') && !(c >= 'a' && c <= 'f')))
                    throw new FormatException("Invalid caller TASM SHA-256");
                if (!result.ContainsKey((hash, ""))) result.Add((hash, ""), new List<Call>());
                foreach (var item in calls)
                {
                    if (!(item is JObject call)) throw new FormatException("Invalid ABI call");
                    var program = call["program"] == null ? "" : Text(call, "program");
                    var key = (hash, program);
                    if (!result.TryGetValue(key, out var parsed)) result.Add(key, parsed = new List<Call>());
                    var accepted = Strings(call, "accepted");
                    if (!TASMAbiContract.ValidRequirements(accepted)) throw new FormatException("Invalid ABI result requirements");
                    parsed.Add(new Call {
                        Fields = Strings(call, "receiverFields"),
                        Accepted = accepted,
                        Prefix = Text(call, "targetPrefix"),
                        Label = Text(call, "label"),
                        Source = Text(call, "source", true),
                        OwnProgram = Flag(call, "ownProgram"),
                        AllOwned = Flag(call, "allOwned"),
                    });
                }
            }
            return result;
        }

    }
}
