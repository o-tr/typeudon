// Copyright (c) 2024 ootr. BSD-2-Clause; see ../LICENSE.udonlz4.
// API and queue contract adapted from UdonLZ4 2127e192fae3d32459093b24314c7f4d9260b3c5.
using System;
using UdonSharp;
using UnityEngine;
using VRC.Udon;

namespace jp.ootr.UdonLZ4
{
    [UdonBehaviourSyncMode(BehaviourSyncMode.Manual)]
    public class UdonLZ4 : UdonSharpBehaviour
    {
        [SerializeField] private UdonBehaviour core;
        [SerializeField] private int maxOutputSize = 256 * 1024 * 1024;
        private UdonSharpBehaviour[] receivers = new UdonSharpBehaviour[0];
        private byte[][] inputs = new byte[0][];
        private long[] capacities = new long[0];
        private int queueHead;
        private int queueCount;
        private bool active;
        private byte[] data = new byte[0];
        private DecompressError error = DecompressError.None;

        public void DecompressAsync(UdonSharpBehaviour self, byte[] src, long maxSize = 0)
        {
            if (src == null) src = new byte[0];
            if (queueHead + queueCount == inputs.Length)
            {
                if (queueHead > 0)
                {
                    Array.Copy(receivers, queueHead, receivers, 0, queueCount);
                    Array.Copy(inputs, queueHead, inputs, 0, queueCount);
                    Array.Copy(capacities, queueHead, capacities, 0, queueCount);
                    for (var i = queueCount; i < queueHead + queueCount; i++)
                    {
                        receivers[i] = null;
                        inputs[i] = null;
                    }
                    queueHead = 0;
                }
                else
                {
                    var size = inputs.Length == 0 ? 4 : inputs.Length * 2;
                    var nextReceivers = new UdonSharpBehaviour[size];
                    var nextInputs = new byte[size][];
                    var nextCapacities = new long[size];
                    Array.Copy(receivers, nextReceivers, queueCount);
                    Array.Copy(inputs, nextInputs, queueCount);
                    Array.Copy(capacities, nextCapacities, queueCount);
                    receivers = nextReceivers;
                    inputs = nextInputs;
                    capacities = nextCapacities;
                }
            }
            var index = queueHead + queueCount;
            receivers[index] = self;
            inputs[index] = src;
            capacities[index] = maxSize;
            queueCount++;
            if (active)
            {
                Debug.Log("[UdonLZ4] DecompressAsync: adding to queue");
                return;
            }
            Debug.Log($"[UdonLZ4] DecompressAsync: start processing {src.Length} bytes");
            active = true;
            SendCustomEventDelayedFrames(nameof(__DecompressItemAsync), 10);
        }

        public void __DecompressItemAsync()
        {
            if (queueCount == 0) { active = false; return; }
            var capacity = capacities[queueHead];
            var input = inputs[queueHead];
            var hasContentSize = input.Length > 4 && (input[4] & 8) != 0;
            core.SetProgramVariable("input", input);
            core.SetProgramVariable("maxOutput", maxOutputSize <= 0 ? int.MaxValue : maxOutputSize);
            core.SetProgramVariable("capacity", hasContentSize ? 0 : capacity < 0 || capacity > 2147483647 ? -1 : (int)capacity);
            core.SetProgramVariable("output", null);
            core.SendCustomEvent("_start");
            ContinueCore();
        }

        public void __PollTypeUdon()
        {
            ContinueCore();
        }

        private void ContinueCore()
        {
            if (core.GetProgramVariable("output") == null)
            {
                SendCustomEventDelayedFrames(nameof(__PollTypeUdon), 1);
                return;
            }
            var input = inputs[queueHead];
            var code = (int)core.GetProgramVariable("error");
            error = input.Length == 0 ? DecompressError.EmptyInput
                : code == 4 && input.Length > 4 && (input[4] & 0xc0) != 0x40
                    ? DecompressError.InvalidVersion
                : code == 4 && input.Length > 5 && ((input[5] >> 4) & 7) < 4
                    ? DecompressError.InvalidBlockSize
                : code == 2 && (input.Length < 6 || input.Length < 7 + ((input[4] & 8) != 0 ? 8 : 0) + ((input[4] & 1) != 0 ? 4 : 0))
                    ? DecompressError.InvalidHeader : MapError(code);
            data = error == DecompressError.None ? (byte[])core.GetProgramVariable("output") : null;
            core.SetProgramVariable("input", null);
            core.SetProgramVariable("output", null);
            if (error != DecompressError.None)
                Debug.LogError($"[UdonLZ4] Failed to decompress: {error}");
            var receiver = receivers[queueHead];
            receivers[queueHead] = null;
            inputs[queueHead] = null;
            queueHead++;
            queueCount--;
            if (queueCount == 0) queueHead = 0;
            if (receiver != null)
                receiver.SendCustomEventDelayedFrames(error == DecompressError.None ? "OnLZ4Decompress" : "OnLZ4DecompressError", 1);
            SendCustomEventDelayedFrames(nameof(__DecompressItemAsync), 2);
        }

        private DecompressError MapError(int code)
        {
            switch (code)
            {
                case 0: return DecompressError.None;
                case 1: case 10: return DecompressError.OutputTooLarge;
                case 3: return DecompressError.InvalidMagicNumber;
                case 4: case 5: return DecompressError.InvalidHeader;
                case 6: return DecompressError.UnsupportedFeature;
                case 7: return DecompressError.InvalidBlockSize;
                case 12: return DecompressError.EmptyInput;
                default: return DecompressError.InvalidBlock;
            }
        }

        public byte[] GetDecompressedData() { return data; }
        public DecompressError GetLastError() { return error; }
        public void ClearDecompressedData() { data = null; }
    }
}
