// Chunked match copies adapt the native decoder and UdonLZ4; see LICENSE.udonlz4 and NOTICE.
// Native array copies use the .NET API contract. Frame parsing follows the LZ4 format requirements:
// https://github.com/lz4/lz4/tree/a9c0521b1f6276f5dbdc48c00e0239d595a7af3b/doc
import { Convert, SystemBitConverter, SystemByteArray, SystemArray } from "@ootr/typeudon/stubs/SystemTypes";
import { UdonTypeConverters as C, type UdonInt, type UdonUInt } from "@ootr/typeudon/stubs/UdonTypes";
import { DecodeError, DecodeResult } from "../lz4/decoder";
import { descriptorChecksum, readLittleEndian32 } from "../lz4/header_hash";

function failure(error: DecodeError): DecodeResult {
  return new DecodeResult(error, new Uint8Array(0));
}

function isSkippable(magic: number): boolean {
  return (magic & 0xfffffff0) === 0x184d2a50;
}

function rotateLeft(value: number, count: number): number {
  return ((value << count) | (value >>> (32 - count))) >>> 0;
}

export async function decodeFrameAsync(source: Uint8Array, outputCapacity: number, automatic = false, maximumOutput = 2147483647): Promise<DecodeResult> {
  if (!Number.isInteger(outputCapacity) || outputCapacity < 0 || outputCapacity > 2147483647) {
    return failure(DecodeError.InvalidCapacity);
  }
  if (!Number.isInteger(maximumOutput) || maximumOutput < 0 || maximumOutput > 2147483647) {
    return failure(DecodeError.InvalidCapacity);
  }
  const inputLength = C.truncToUdonInt(source.length);
  if (inputLength < 0n) return failure(DecodeError.InvalidCapacity);
  // A yielded decode must not observe changes to the caller's buffer midway through a frame.
  const input = new Uint8Array(Number(inputLength));
  SystemArray.CopyNative(source, 0n as UdonInt, input, 0n as UdonInt, inputLength);
  const magic = readLittleEndian32(input, 0);
  if (magic === undefined) return failure(DecodeError.Truncated);
  if (isSkippable(magic)) return failure(DecodeError.UnsupportedFeature);
  if (magic !== 0x184d2204) return failure(DecodeError.InvalidMagic);
  const flags = input[4];
  const descriptor = input[5];
  if (flags === undefined || descriptor === undefined) return failure(DecodeError.Truncated);
  const descriptorLength = 2 + ((flags & 8) !== 0 ? 8 : 0) + ((flags & 1) !== 0 ? 4 : 0);
  const checksumPosition = 4 + descriptorLength;
  const expectedChecksum = input[checksumPosition];
  if (expectedChecksum === undefined) return failure(DecodeError.Truncated);
  const sizeCode = (descriptor >>> 4) & 7;
  if ((flags >>> 6) !== 1 || (flags & 2) !== 0 || (descriptor & 0x8f) !== 0 || sizeCode < 4) {
    return failure(DecodeError.InvalidHeader);
  }
  const checksum = descriptorChecksum(input, 4, descriptorLength);
  if (checksum === undefined) return failure(DecodeError.Truncated);
  if (checksum !== expectedChecksum) return failure(DecodeError.HeaderChecksum);
  let declaredSize = -1;
  if ((flags & 8) !== 0) {
    const low = readLittleEndian32(input, 6);
    const high = readLittleEndian32(input, 10);
    if (low === undefined || high === undefined) return failure(DecodeError.Truncated);
    declaredSize = high === 0 ? low : -2;
  }
  const blockLimit = 1 << (8 + 2 * sizeCode);
  const independent = (flags & 0x20) !== 0;
  const blockChecksum = (flags & 0x10) !== 0;
  const contentChecksum = (flags & 0x04) !== 0;
  // Automatic sizing sees untrusted compressed data before content checksums can be verified.
  if (automatic && outputCapacity === 0 && contentChecksum && maximumOutput > 268435456) maximumOutput = 268435456;
  let position = checksumPosition + 1;
  let written = 0;
  let validatedBlockChecksums = false;
  if (automatic && outputCapacity === 0) {
    if (declaredSize === -2) return failure(DecodeError.InvalidCapacity);
    if (declaredSize > 2147483647) return failure(DecodeError.InvalidCapacity);
    if (declaredSize > maximumOutput) return failure(DecodeError.OutputCapacity);
    {
      let cursor = position;
      let capacity = 0;
      let exactNeeded = declaredSize >= 0;
      while (!exactNeeded) {
        const header = readLittleEndian32(input, cursor);
        if (header === undefined) return failure(DecodeError.Truncated);
        cursor += 4;
        if (header === 0) break;
        const raw = (header & 0x80000000) !== 0;
        const size = header & 0x7fffffff;
        if (size > blockLimit) return failure(DecodeError.InvalidBlockSize);
        if (size > input.length - cursor) return failure(DecodeError.Truncated);
        const upperBound = size * 255;
        capacity += raw ? size : (upperBound < blockLimit ? upperBound : blockLimit);
        // A loose bound larger than the input can allocate much more than the output.
        if (capacity > input.length || capacity > maximumOutput) { exactNeeded = true; break; }
        cursor += size;
        if (blockChecksum) {
          if (input.length - cursor < 4) return failure(DecodeError.Truncated);
          cursor += 4;
        }
      }
      if (exactNeeded) {
        cursor = position;
        capacity = 0;
        while (true) {
          const header = readLittleEndian32(input, cursor);
          if (header === undefined) return failure(DecodeError.Truncated);
          cursor += 4;
          if (header === 0) {
            if (contentChecksum) {
              if (input.length - cursor < 4) return failure(DecodeError.Truncated);
              cursor += 4;
            }
            if (cursor !== input.length) {
              const nextMagic = readLittleEndian32(input, cursor);
              if (nextMagic !== undefined && (nextMagic === 0x184d2204 || isSkippable(nextMagic))) return failure(DecodeError.UnsupportedFeature);
              return failure(DecodeError.TrailingData);
            }
            break;
          }
          const raw = (header & 0x80000000) !== 0;
          const size = header & 0x7fffffff;
          if (size > blockLimit) return failure(DecodeError.InvalidBlockSize);
          if (size > input.length - cursor) return failure(DecodeError.Truncated);
          const end = cursor + size;
          let decoded = 0;
          if (raw) {
            decoded = size;
            cursor = end;
          } else {
            let exactCursor = C.truncToUdonInt(cursor);
            const exactEnd = C.truncToUdonInt(end);
            const exactLimit = C.truncToUdonInt(blockLimit);
            const priorHistory = independent ? 0n as UdonInt : C.truncToUdonInt(capacity);
            const exactFastOffsets = SystemByteArray.Length(input) - exactEnd >= 2n &&
              SystemBitConverter.ToUInt32(input, 0n as UdonInt) === (0x184d2204n as UdonUInt);
            let exactDecoded = 0n as UdonInt;
            let exactHadMatch = false;
            let exactLastMatchStart = 0n as UdonInt;
            let exactComplete = false;
            while (exactCursor < exactEnd) {
              const token = Convert.ToInt32(SystemByteArray.Get(input, exactCursor));
              exactCursor = (exactCursor + 1n) as UdonInt;
              let literals = (token >> 4n) as UdonInt;
              if (literals === 15n) {
                let extension = 255n as UdonInt;
                while (extension === 255n) {
                  if (exactCursor >= exactEnd) return failure(DecodeError.Truncated);
                  extension = Convert.ToInt32(SystemByteArray.Get(input, exactCursor));
                  exactCursor = (exactCursor + 1n) as UdonInt;
                  literals = (literals + extension) as UdonInt;
                }
              }
              if (literals > exactEnd - exactCursor) return failure(DecodeError.Truncated);
              exactDecoded = (exactDecoded + literals) as UdonInt;
              if (exactDecoded > exactLimit) return failure(DecodeError.InvalidBlockSize);
              exactCursor = (exactCursor + literals) as UdonInt;
              if (exactCursor === exactEnd) {
                if (exactHadMatch && (literals < 5n || exactDecoded - exactLastMatchStart < 12n)) return failure(DecodeError.InvalidBlock);
                exactComplete = true;
                break;
              }
              if (exactEnd - exactCursor < 2n) return failure(DecodeError.Truncated);
              let offset: UdonInt;
              if (exactFastOffsets) {
                offset = (SystemBitConverter.ToInt32(input, exactCursor) & 65535n) as UdonInt;
              } else {
                const low = Convert.ToInt32(SystemByteArray.Get(input, exactCursor));
                const high = Convert.ToInt32(SystemByteArray.Get(input, (exactCursor + 1n) as UdonInt));
                offset = (low | (high << 8n)) as UdonInt;
              }
              if (offset === 0n || (offset > exactDecoded && offset - exactDecoded > priorHistory)) return failure(DecodeError.InvalidOffset);
              exactCursor = (exactCursor + 2n) as UdonInt;
              let matchLength = ((token & 15n) + 4n) as UdonInt;
              if (matchLength === 19n) {
                let extension = 255n as UdonInt;
                while (extension === 255n) {
                  if (exactCursor >= exactEnd) return failure(DecodeError.Truncated);
                  extension = Convert.ToInt32(SystemByteArray.Get(input, exactCursor));
                  exactCursor = (exactCursor + 1n) as UdonInt;
                  matchLength = (matchLength + extension) as UdonInt;
                }
              }
              exactHadMatch = true;
              exactLastMatchStart = exactDecoded;
              exactDecoded = (exactDecoded + matchLength) as UdonInt;
              if (exactDecoded > exactLimit) return failure(DecodeError.InvalidBlockSize);
            }
            if (!exactComplete) return failure(DecodeError.InvalidBlock);
            decoded = Number(exactDecoded);
            cursor = Number(exactCursor);
          }
          capacity += decoded;
          if (capacity > 2147483647) return failure(DecodeError.InvalidCapacity);
          if (capacity > maximumOutput) return failure(DecodeError.OutputCapacity);
          if (blockChecksum) {
            const expected = readLittleEndian32(input, cursor);
            if (expected === undefined) return failure(DecodeError.Truncated);
            const expectedChecksum = expected;
            const checksumInput = input;
            const checksumStart = end - size;
            const checksumLength = size;
            // A synchronous helper cannot yield while scanning a block.
            // XXH32: https://github.com/Cyan4973/xxHash/blob/b8fc6ca8e3a140d23f0eaad57897434d40740bce/doc/xxhash_spec.md
            if (checksumLength < 0 || checksumStart < 0 || checksumStart > checksumInput.length - checksumLength) return failure(DecodeError.InvalidBlock);
            const prime1 = 0x9e3779b1;
            const prime2 = 0x85ebca77;
            const prime3 = 0xc2b2ae3d;
            const prime4 = 0x27d4eb2f;
            const prime5 = 0x165667b1;
            let hash = (prime5 + checksumLength) >>> 0;
            let hashPosition = checksumStart;
            const hashEnd = checksumStart + checksumLength;
            if (checksumLength >= 16) {
              let a = (prime1 + prime2) >>> 0, b = prime2, c = 0, d = (-prime1) >>> 0;
              while (hashPosition <= hashEnd - 16) {
                const x = readLittleEndian32(checksumInput, hashPosition);
                const y = readLittleEndian32(checksumInput, hashPosition + 4);
                const z = readLittleEndian32(checksumInput, hashPosition + 8);
                const w = readLittleEndian32(checksumInput, hashPosition + 12);
                if (x === undefined || y === undefined || z === undefined || w === undefined) return failure(DecodeError.InvalidBlock);
                a = Math.imul(rotateLeft((a + Math.imul(x, prime2)) >>> 0, 13), prime1) >>> 0;
                b = Math.imul(rotateLeft((b + Math.imul(y, prime2)) >>> 0, 13), prime1) >>> 0;
                c = Math.imul(rotateLeft((c + Math.imul(z, prime2)) >>> 0, 13), prime1) >>> 0;
                d = Math.imul(rotateLeft((d + Math.imul(w, prime2)) >>> 0, 13), prime1) >>> 0;
                hashPosition += 16;
              }
              hash = (rotateLeft(a, 1) + rotateLeft(b, 7) + rotateLeft(c, 12) + rotateLeft(d, 18) + checksumLength) >>> 0;
            }
            while (hashPosition <= hashEnd - 4) {
              const lane = readLittleEndian32(checksumInput, hashPosition);
              if (lane === undefined) return failure(DecodeError.InvalidBlock);
              hash = (hash + Math.imul(lane, prime3)) >>> 0;
              hash = Math.imul(rotateLeft(hash, 17), prime4) >>> 0;
              hashPosition += 4;
            }
            while (hashPosition < hashEnd) {
              const byte = checksumInput[hashPosition];
              if (byte === undefined) return failure(DecodeError.InvalidBlock);
              hash = (hash + Math.imul(byte, prime5)) >>> 0;
              hash = Math.imul(rotateLeft(hash, 11), prime1) >>> 0;
              hashPosition += 1;
            }
            hash ^= hash >>> 15;
            hash = Math.imul(hash, prime2) >>> 0;
            hash ^= hash >>> 13;
            hash = Math.imul(hash, prime3) >>> 0;
            hash ^= hash >>> 16;
            if ((hash >>> 0) !== expectedChecksum) return failure(DecodeError.InvalidBlock);
            cursor += 4;
          }
        }
        validatedBlockChecksums = blockChecksum;
      }
      if (declaredSize >= 0 && capacity !== declaredSize) return failure(DecodeError.InvalidBlock);
      outputCapacity = capacity;
    }
  }
  if (!Number.isInteger(outputCapacity) || outputCapacity < 0 || outputCapacity > 2147483647) return failure(DecodeError.InvalidCapacity);
  if (outputCapacity > maximumOutput) return failure(DecodeError.OutputCapacity);
  const nativeCapacity = C.truncToUdonInt(outputCapacity);
  if (nativeCapacity < 0n) return failure(DecodeError.InvalidCapacity);
  const output = new Uint8Array(Number(nativeCapacity));
  while (true) {
    const header = readLittleEndian32(input, position);
    if (header === undefined) return failure(DecodeError.Truncated);
    position += 4;
    const finished = header === 0;
    let checksumInput = input;
    let checksumStart = 0;
    let checksumLength = 0;
    let expectedChecksum = 0;
    let hasChecksum = false;
    if (finished) {
      if (contentChecksum) {
        const expected = readLittleEndian32(input, position);
        if (expected === undefined) return failure(DecodeError.Truncated);
        expectedChecksum = expected;
        checksumInput = output;
        checksumLength = written;
        hasChecksum = true;
        position += 4;
      }
    } else {
      const raw = (header & 0x80000000) !== 0;
      const size = header & 0x7fffffff;
      if (size > blockLimit) return failure(DecodeError.InvalidBlockSize);
      if (size > input.length - position) return failure(DecodeError.Truncated);
      const end = position + size;
      if (raw) {
        if (end - position > output.length - written) return failure(DecodeError.OutputCapacity);
        const count = end - position;
        SystemArray.CopyNative(input, C.truncToUdonInt(position), output, C.truncToUdonInt(written), C.truncToUdonInt(count));
        position += count;
        written += count;
      } else {
        let complete = false;
        const outputLength = SystemByteArray.Length(output);
        const nativeBlockLimit = C.truncToUdonInt(blockLimit);
        const endIndex = C.truncToUdonInt(end);
        const lastOffsetPosition = (endIndex - 2n) as UdonInt;
        // The validated magic also identifies little-endian native reads. The extra
        // two bytes may belong to the next block; only the low two are used.
        const fastOffsets = SystemByteArray.Length(input) - endIndex >= 2n &&
          SystemBitConverter.ToUInt32(input, 0n as UdonInt) === (0x184d2204n as UdonUInt);
        let nativePosition = C.truncToUdonInt(position);
        let nativeWritten = C.truncToUdonInt(written);
        const blockStart = nativeWritten;
        // A block may extend past Int32.MaxValue even though an array cannot.
        let blockEnd = 2147483647n as UdonInt;
        if (blockStart <= 2147483647n - nativeBlockLimit) blockEnd = (blockStart + nativeBlockLimit) as UdonInt;
        // One bound keeps the addition in Int32; the failure path distinguishes limits.
        const safeEnd = blockEnd < outputLength ? blockEnd : outputLength;
        const historyStart = independent ? blockStart : 0n as UdonInt;
        let hadMatch = false;
        let lastMatchStart = blockStart;
        while (nativePosition < endIndex) {
          const token = Convert.ToInt32(SystemByteArray.Get(input, nativePosition));
          nativePosition = (nativePosition + 1n) as UdonInt;
          let nativeLiteralLength = (token >> 4n) as UdonInt;
          if (nativeLiteralLength === 15n) {
            // A 4 MiB encoded block cannot overflow the Int32 extension sum.
            let extended = 15n as UdonInt;
            if (nativePosition >= endIndex) return failure(DecodeError.Truncated);
            const first = Convert.ToInt32(SystemByteArray.Get(input, nativePosition));
            nativePosition = (nativePosition + 1n) as UdonInt;
            extended = (extended + first) as UdonInt;
            if (first === 255n) {
              while (nativePosition <= endIndex - 16n) {
                if (SystemBitConverter.ToUInt32(input, nativePosition) !== (4294967295n as UdonUInt)) break;
                nativePosition = (nativePosition + 4n) as UdonInt;
                extended = (extended + 1020n) as UdonInt;
              }
              while (true) {
                if (nativePosition >= endIndex) return failure(DecodeError.Truncated);
                const extension = Convert.ToInt32(SystemByteArray.Get(input, nativePosition));
                nativePosition = (nativePosition + 1n) as UdonInt;
                extended = (extended + extension) as UdonInt;
                if (extension !== 255n) break;
              }
            }
            nativeLiteralLength = extended;
          }
          // The cursors already satisfy all three bounds when the span is empty.
          if (nativeLiteralLength !== 0n) {
            if (nativeLiteralLength > endIndex - nativePosition) return failure(DecodeError.Truncated);
            if (nativeLiteralLength > safeEnd - nativeWritten) {
              if (nativeLiteralLength > nativeBlockLimit - (nativeWritten - blockStart)) return failure(DecodeError.InvalidBlockSize);
              return failure(DecodeError.OutputCapacity);
            }
            const nextWritten = (nativeWritten + nativeLiteralLength) as UdonInt;
            // Both spans were checked above, so checked Copy would repeat those checks.
            SystemArray.CopyNative(input, nativePosition, output, nativeWritten, nativeLiteralLength);
            nativePosition = (nativePosition + nativeLiteralLength) as UdonInt;
            nativeWritten = nextWritten;
          }
          if (nativePosition === endIndex) {
            if (hadMatch && (nativeLiteralLength < 5n || nativeWritten - lastMatchStart < 12n)) return failure(DecodeError.InvalidBlock);
            position = Number(nativePosition);
            written = Number(nativeWritten);
            complete = true;
            break;
          }
          if (nativePosition > lastOffsetPosition) return failure(DecodeError.Truncated);
          let nativeOffset: UdonInt;
          if (fastOffsets) {
            nativeOffset = (SystemBitConverter.ToInt32(input, nativePosition) & 65535n) as UdonInt;
          } else {
            const low = Convert.ToInt32(SystemByteArray.Get(input, nativePosition));
            const high = Convert.ToInt32(SystemByteArray.Get(input, (nativePosition + 1n) as UdonInt));
            nativeOffset = (low | (high << 8n)) as UdonInt;
          }
          nativePosition = (nativePosition + 2n) as UdonInt;
          // The offset is at most 65535 and nativeWritten is nonnegative, so
          // subtraction stays in Int32 even for an invalid back-reference.
          const matchSource = (nativeWritten - nativeOffset) as UdonInt;
          if (nativeOffset === 0n || matchSource < historyStart) return failure(DecodeError.InvalidOffset);
          let nativeLength = ((token & 15n) + 4n) as UdonInt;
          if (nativeLength === 19n) {
              let extended = 15n as UdonInt;
            if (nativePosition >= endIndex) return failure(DecodeError.Truncated);
            const first = Convert.ToInt32(SystemByteArray.Get(input, nativePosition));
            nativePosition = (nativePosition + 1n) as UdonInt;
            extended = (extended + first) as UdonInt;
            if (first === 255n) {
              while (nativePosition <= endIndex - 16n) {
                if (SystemBitConverter.ToUInt32(input, nativePosition) !== (4294967295n as UdonUInt)) break;
                nativePosition = (nativePosition + 4n) as UdonInt;
                extended = (extended + 1020n) as UdonInt;
              }
              while (true) {
                if (nativePosition >= endIndex) return failure(DecodeError.Truncated);
                const extension = Convert.ToInt32(SystemByteArray.Get(input, nativePosition));
                nativePosition = (nativePosition + 1n) as UdonInt;
                extended = (extended + extension) as UdonInt;
                if (extension !== 255n) break;
              }
            }
            nativeLength = (extended + 4n) as UdonInt;
          }
          if (nativeLength > safeEnd - nativeWritten) {
            if (nativeLength > nativeBlockLimit - (nativeWritten - blockStart)) return failure(DecodeError.InvalidBlockSize);
            return failure(DecodeError.OutputCapacity);
          }
          const nextWritten = (nativeWritten + nativeLength) as UdonInt;
          hadMatch = true;
          lastMatchStart = nativeWritten;
          // Each native copy reads only a validated, already-produced prefix.
          // Copying the whole overlapping match once would snapshot unexpanded bytes.
          const matchIndex = nativeWritten;
          if (nativeOffset >= nativeLength) {
            SystemArray.CopyNative(output, matchSource, output, matchIndex, nativeLength);
          } else {
            let produced = nativeOffset;
            if (nativeOffset === 1n) {
              const fill = SystemByteArray.Get(output, matchSource);
              SystemByteArray.Set(output, matchIndex, fill);
              SystemByteArray.Set(output, (matchIndex + 1n) as UdonInt, fill);
              SystemByteArray.Set(output, (matchIndex + 2n) as UdonInt, fill);
              SystemByteArray.Set(output, (matchIndex + 3n) as UdonInt, fill);
              produced = 4n as UdonInt;
            } else {
              SystemArray.CopyNative(output, matchSource, output, matchIndex, produced);
            }
            while (produced < nativeLength) {
              const remaining = (nativeLength - produced) as UdonInt;
              const count = produced < remaining ? produced : remaining;
              SystemArray.CopyNative(output, matchIndex, output, (matchIndex + produced) as UdonInt, count);
              produced = (produced + count) as UdonInt;
            }
          }
          nativeWritten = nextWritten;
        }
        if (!complete) return failure(DecodeError.InvalidBlock);
      }
      if (blockChecksum) {
        const expected = readLittleEndian32(input, position);
        if (expected === undefined) return failure(DecodeError.Truncated);
        if (!validatedBlockChecksums) {
          expectedChecksum = expected;
          checksumStart = end - size;
          checksumLength = size;
          hasChecksum = true;
        }
        position += 4;
      }
    }
    if (hasChecksum) {
      // XXH32: https://github.com/Cyan4973/xxHash/blob/b8fc6ca8e3a140d23f0eaad57897434d40740bce/doc/xxhash_spec.md
      if (checksumLength < 0 || checksumStart < 0 || checksumStart > checksumInput.length - checksumLength) return failure(DecodeError.InvalidBlock);
      const prime1 = 0x9e3779b1;
      const prime2 = 0x85ebca77;
      const prime3 = 0xc2b2ae3d;
      const prime4 = 0x27d4eb2f;
      const prime5 = 0x165667b1;
      let hash = (prime5 + checksumLength) >>> 0;
      let hashPosition = checksumStart;
      const hashEnd = checksumStart + checksumLength;
      if (checksumLength >= 16) {
        let a = (prime1 + prime2) >>> 0, b = prime2, c = 0, d = (-prime1) >>> 0;
        while (hashPosition <= hashEnd - 16) {
          const x = readLittleEndian32(checksumInput, hashPosition);
          const y = readLittleEndian32(checksumInput, hashPosition + 4);
          const z = readLittleEndian32(checksumInput, hashPosition + 8);
          const w = readLittleEndian32(checksumInput, hashPosition + 12);
          if (x === undefined || y === undefined || z === undefined || w === undefined) return failure(DecodeError.InvalidBlock);
          a = Math.imul(rotateLeft((a + Math.imul(x, prime2)) >>> 0, 13), prime1) >>> 0;
          b = Math.imul(rotateLeft((b + Math.imul(y, prime2)) >>> 0, 13), prime1) >>> 0;
          c = Math.imul(rotateLeft((c + Math.imul(z, prime2)) >>> 0, 13), prime1) >>> 0;
          d = Math.imul(rotateLeft((d + Math.imul(w, prime2)) >>> 0, 13), prime1) >>> 0;
          hashPosition += 16;
        }
        hash = (rotateLeft(a, 1) + rotateLeft(b, 7) + rotateLeft(c, 12) + rotateLeft(d, 18) + checksumLength) >>> 0;
      }
      while (hashPosition <= hashEnd - 4) {
        const lane = readLittleEndian32(checksumInput, hashPosition);
        if (lane === undefined) return failure(DecodeError.InvalidBlock);
        hash = (hash + Math.imul(lane, prime3)) >>> 0;
        hash = Math.imul(rotateLeft(hash, 17), prime4) >>> 0;
        hashPosition += 4;
      }
      while (hashPosition < hashEnd) {
        const byte = checksumInput[hashPosition];
        if (byte === undefined) return failure(DecodeError.InvalidBlock);
        hash = (hash + Math.imul(byte, prime5)) >>> 0;
        hash = Math.imul(rotateLeft(hash, 11), prime1) >>> 0;
        hashPosition += 1;
      }
      hash ^= hash >>> 15;
      hash = Math.imul(hash, prime2) >>> 0;
      hash ^= hash >>> 13;
      hash = Math.imul(hash, prime3) >>> 0;
      hash ^= hash >>> 16;
      if ((hash >>> 0) !== expectedChecksum) return failure(DecodeError.InvalidBlock);
    }
    if (finished) {
      if (declaredSize !== -1 && declaredSize !== written) return failure(DecodeError.InvalidBlock);
      if (position !== input.length) {
        const nextMagic = readLittleEndian32(input, position);
        if (nextMagic !== undefined && (nextMagic === 0x184d2204 || isSkippable(nextMagic))) {
          return failure(DecodeError.UnsupportedFeature);
        }
        return failure(DecodeError.TrailingData);
      }
      return new DecodeResult(DecodeError.None, written === output.length ? output : output.slice(0, written));
    }
  }
}
