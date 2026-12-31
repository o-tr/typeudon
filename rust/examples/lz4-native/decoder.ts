import { Convert, SystemArray, SystemByteArray, SystemBitConverter } from "@ootr/typeudon/stubs/SystemTypes";
import { UdonTypeConverters, type UdonInt, type UdonUInt } from "@ootr/typeudon/stubs/UdonTypes";
// Native fast paths adapt UdonLZ4; see LICENSE.udonlz4 and NOTICE.
// Frame semantics follow the LZ4 format requirements:
// https://github.com/lz4/lz4/tree/a9c0521b1f6276f5dbdc48c00e0239d595a7af3b/doc
import { descriptorChecksum, readLittleEndian32, xxhash32 } from "./header_hash";

export enum DecodeError {
  None = 0,
  InvalidCapacity = 1,
  Truncated = 2,
  InvalidMagic = 3,
  InvalidHeader = 4,
  HeaderChecksum = 5,
  UnsupportedFeature = 6,
  InvalidBlockSize = 7,
  InvalidOffset = 8,
  InvalidBlock = 9,
  OutputCapacity = 10,
  TrailingData = 11,
}

export class DecodeResult {
  constructor(public readonly error: DecodeError, public readonly data: Uint8Array) {}
}

function failure(error: DecodeError): DecodeResult {
  return new DecodeResult(error, new Uint8Array(0));
}

function isSkippable(magic: number): boolean {
  return (magic & 0xfffffff0) === 0x184d2a50;
}

class FrameDecoder {
  private readonly output: Uint8Array;
  private written: number = 0;

  constructor(
    private readonly input: Uint8Array,
    private position: number,
    capacity: number,
    private readonly blockLimit: number,
    private readonly independent: boolean,
    private readonly blockChecksum: boolean,
    private readonly contentChecksum: boolean,
    private readonly declaredSize: number,
  ) {
    this.output = new Uint8Array(capacity);
  }

  private rawBlock(end: number): DecodeError {
    if (end - this.position > this.output.length - this.written) return DecodeError.OutputCapacity;
    const count = end - this.position;
    SystemArray.Copy(this.input, UdonTypeConverters.truncToUdonInt(this.position), this.output, UdonTypeConverters.truncToUdonInt(this.written), UdonTypeConverters.truncToUdonInt(count));
    this.position += count;
    this.written += count;
    return DecodeError.None;
  }

  private compressedBlock(end: number): DecodeError {
    const input = this.input;
    const output = this.output;
    const outputLength = SystemByteArray.Length(output);
    const blockLimit = UdonTypeConverters.truncToUdonInt(this.blockLimit);
    const endIndex = UdonTypeConverters.truncToUdonInt(end);
    const lastOffsetPosition = (endIndex - 2n) as UdonInt;
    // The validated magic also identifies little-endian native reads. The extra
    // two bytes may belong to the next block; only the low two are used.
    const fastOffsets = SystemByteArray.Length(input) - endIndex >= 2n &&
      SystemBitConverter.ToUInt32(input, 0n as UdonInt) === (0x184d2204n as UdonUInt);
    let position = UdonTypeConverters.truncToUdonInt(this.position);
    let written = UdonTypeConverters.truncToUdonInt(this.written);
    const blockStart = written;
    // A block may extend past Int32.MaxValue even though an array cannot.
    let blockEnd = 2147483647n as UdonInt;
    if (blockStart <= 2147483647n - blockLimit) blockEnd = (blockStart + blockLimit) as UdonInt;
    // One bound keeps the addition in Int32; the failure path distinguishes limits.
    const safeEnd = blockEnd < outputLength ? blockEnd : outputLength;
    const historyStart = this.independent ? blockStart : 0n as UdonInt;
    let hadMatch = false;
    let lastMatchStart = blockStart;
    while (position < endIndex) {
      const token = Convert.ToInt32(SystemByteArray.Get(input, position));
      position = (position + 1n) as UdonInt;
      let nativeLiteralLength = (token >> 4n) as UdonInt;
      if (nativeLiteralLength === 15n) {
        // Kept inline because compiler call expansion cannot remove cursor field round trips.
        // A 4 MiB encoded block cannot overflow the Int32 extension sum.
        let extended = 15n as UdonInt;
        if (position >= endIndex) return DecodeError.Truncated;
        const first = Convert.ToInt32(SystemByteArray.Get(input, position));
        position = (position + 1n) as UdonInt;
        extended = (extended + first) as UdonInt;
        if (first === 255n) {
          while (position <= endIndex - 16n) {
            if (SystemBitConverter.ToUInt32(input, position) !== (4294967295n as UdonUInt)) break;
            position = (position + 4n) as UdonInt;
            extended = (extended + 1020n) as UdonInt;
          }
          while (true) {
            if (position >= endIndex) return DecodeError.Truncated;
            const extension = Convert.ToInt32(SystemByteArray.Get(input, position));
            position = (position + 1n) as UdonInt;
            extended = (extended + extension) as UdonInt;
            if (extension !== 255n) break;
          }
        }
        nativeLiteralLength = extended;
      }
      // The cursors already satisfy all three bounds when the span is empty.
      if (nativeLiteralLength !== 0n) {
        if (nativeLiteralLength > endIndex - position) return DecodeError.Truncated;
        if (nativeLiteralLength > safeEnd - written) {
          if (nativeLiteralLength > blockLimit - (written - blockStart)) return DecodeError.InvalidBlockSize;
          return DecodeError.OutputCapacity;
        }
        const nextWritten = (written + nativeLiteralLength) as UdonInt;
        // Both spans were checked above, so checked Copy would repeat those checks.
        SystemArray.CopyNative(input, position, output, written, nativeLiteralLength);
        position = (position + nativeLiteralLength) as UdonInt;
        written = nextWritten;
      }
      if (position === endIndex) {
        if (hadMatch && (nativeLiteralLength < 5n || written - lastMatchStart < 12n)) return DecodeError.InvalidBlock;
        this.position = Number(position);
        this.written = Number(written);
        return DecodeError.None;
      }
      if (position > lastOffsetPosition) return DecodeError.Truncated;
      let nativeOffset: UdonInt;
      if (fastOffsets) {
        nativeOffset = (SystemBitConverter.ToInt32(input, position) & 65535n) as UdonInt;
      } else {
        const low = Convert.ToInt32(SystemByteArray.Get(input, position));
        const high = Convert.ToInt32(SystemByteArray.Get(input, (position + 1n) as UdonInt));
        nativeOffset = (low | (high << 8n)) as UdonInt;
      }
      position = (position + 2n) as UdonInt;
      if (nativeOffset === 0n || nativeOffset > written - historyStart) return DecodeError.InvalidOffset;
      let nativeLength = ((token & 15n) + 4n) as UdonInt;
      if (nativeLength === 19n) {
        // The literal path is duplicated to avoid the same cursor field round trips.
        let extended = 15n as UdonInt;
        if (position >= endIndex) return DecodeError.Truncated;
        const first = Convert.ToInt32(SystemByteArray.Get(input, position));
        position = (position + 1n) as UdonInt;
        extended = (extended + first) as UdonInt;
        if (first === 255n) {
          while (position <= endIndex - 16n) {
            if (SystemBitConverter.ToUInt32(input, position) !== (4294967295n as UdonUInt)) break;
            position = (position + 4n) as UdonInt;
            extended = (extended + 1020n) as UdonInt;
          }
          while (true) {
            if (position >= endIndex) return DecodeError.Truncated;
            const extension = Convert.ToInt32(SystemByteArray.Get(input, position));
            position = (position + 1n) as UdonInt;
            extended = (extended + extension) as UdonInt;
            if (extension !== 255n) break;
          }
        }
        nativeLength = (extended + 4n) as UdonInt;
      }
      if (nativeLength > safeEnd - written) {
        if (nativeLength > blockLimit - (written - blockStart)) return DecodeError.InvalidBlockSize;
        return DecodeError.OutputCapacity;
      }
      const nextWritten = (written + nativeLength) as UdonInt;
      hadMatch = true;
      lastMatchStart = written;
      // Each native copy reads only a validated, already-produced prefix.
      // Copying the whole overlapping match once would snapshot unexpanded bytes.
      const matchIndex = written;
      if (nativeOffset >= nativeLength) {
        SystemArray.CopyNative(output, (matchIndex - nativeOffset) as UdonInt, output, matchIndex, nativeLength);
      } else {
        let produced = nativeOffset;
        if (nativeOffset === 1n) {
          const fill = SystemByteArray.Get(output, (matchIndex - 1n) as UdonInt);
          SystemByteArray.Set(output, matchIndex, fill);
          SystemByteArray.Set(output, (matchIndex + 1n) as UdonInt, fill);
          SystemByteArray.Set(output, (matchIndex + 2n) as UdonInt, fill);
          SystemByteArray.Set(output, (matchIndex + 3n) as UdonInt, fill);
          produced = 4n as UdonInt;
        } else {
          SystemArray.CopyNative(output, (matchIndex - nativeOffset) as UdonInt, output, matchIndex, produced);
        }
        while (produced < nativeLength) {
          const remaining = (nativeLength - produced) as UdonInt;
          const count = produced < remaining ? produced : remaining;
          SystemArray.CopyNative(output, matchIndex, output, (matchIndex + produced) as UdonInt, count);
          produced = (produced + count) as UdonInt;
        }
      }
      written = nextWritten;
    }
    return DecodeError.InvalidBlock;
  }

  private finish(): DecodeResult {
    if (this.declaredSize !== -1 && this.declaredSize !== this.written) return failure(DecodeError.InvalidBlock);
    if (this.position !== this.input.length) {
      const nextMagic = readLittleEndian32(this.input, UdonTypeConverters.truncToUdonInt(this.position));
      if (nextMagic !== undefined && (nextMagic === 0x184d2204 || isSkippable(nextMagic))) {
        return failure(DecodeError.UnsupportedFeature);
      }
      return failure(DecodeError.TrailingData);
    }
    // Each decode owns a fresh private buffer; no later decoder can overwrite it.
    if (this.written === this.output.length) return new DecodeResult(DecodeError.None, this.output);
    const data = new Uint8Array(this.written);
    SystemArray.Copy(this.output, data, UdonTypeConverters.truncToUdonInt(this.written));
    return new DecodeResult(DecodeError.None, data);
  }

  run(): DecodeResult {
    while (true) {
      const header = readLittleEndian32(this.input, UdonTypeConverters.truncToUdonInt(this.position));
      if (header === undefined) return failure(DecodeError.Truncated);
      this.position += 4;
      if (header === 0) {
        if (this.contentChecksum) {
          const expected = readLittleEndian32(this.input, UdonTypeConverters.truncToUdonInt(this.position));
          if (expected === undefined) return failure(DecodeError.Truncated);
          const checksum = xxhash32(this.output, 0n as UdonInt, UdonTypeConverters.truncToUdonInt(this.written));
          if (checksum === undefined) return failure(DecodeError.InvalidBlock);
          const signed = Number(checksum);
          if ((signed < 0 ? signed + 4294967296 : signed) !== expected) return failure(DecodeError.InvalidBlock);
          this.position += 4;
        }
        return this.finish();
      }
      const raw = (header & 0x80000000) !== 0;
      const size = header & 0x7fffffff;
      if (size > this.blockLimit) return failure(DecodeError.InvalidBlockSize);
      if (size > this.input.length - this.position) return failure(DecodeError.Truncated);
      const end = this.position + size;
      const error = raw ? this.rawBlock(end) : this.compressedBlock(end);
      if (error !== DecodeError.None) return failure(error);
      if (this.blockChecksum) {
        const expected = readLittleEndian32(this.input, UdonTypeConverters.truncToUdonInt(this.position));
        if (expected === undefined) return failure(DecodeError.Truncated);
        const checksum = xxhash32(this.input, UdonTypeConverters.truncToUdonInt(end - size), UdonTypeConverters.truncToUdonInt(size));
        if (checksum === undefined) return failure(DecodeError.InvalidBlock);
        const signed = Number(checksum);
        if ((signed < 0 ? signed + 4294967296 : signed) !== expected) return failure(DecodeError.InvalidBlock);
        this.position += 4;
      }
    }
  }
}

// Resource policy for this synchronous decoder, independent of the compiler's
// analysis limits. Unsupported frame features are rejected after descriptor HC.
export function decodeFrame(input: Uint8Array, outputCapacity: number): DecodeResult {
  if (!Number.isInteger(outputCapacity) || outputCapacity < 0 || outputCapacity > 2147483647) {
    return failure(DecodeError.InvalidCapacity);
  }
  const magic = readLittleEndian32(input, 0n as UdonInt);
  if (magic === undefined) return failure(DecodeError.Truncated);
  if (isSkippable(magic)) return failure(DecodeError.UnsupportedFeature);
  if (magic !== 0x184d2204) return failure(DecodeError.InvalidMagic);
  if (SystemByteArray.Length(input) < 6n) return failure(DecodeError.Truncated);
  const flags = Convert.ToInt32(SystemByteArray.Get(input, 4n as UdonInt));
  const descriptor = Convert.ToInt32(SystemByteArray.Get(input, 5n as UdonInt));
  let descriptorLength = 2n as UdonInt;
  if ((flags & 8n) !== 0n) descriptorLength = (descriptorLength + 8n) as UdonInt;
  if ((flags & 1n) !== 0n) descriptorLength = (descriptorLength + 4n) as UdonInt;
  const checksumPosition = (4n + descriptorLength) as UdonInt;
  if (checksumPosition >= SystemByteArray.Length(input)) return failure(DecodeError.Truncated);
  const expectedChecksum = Convert.ToInt32(SystemByteArray.Get(input, checksumPosition));
  const sizeCode = ((descriptor >> 4n) & 7n) as UdonInt;
  if ((flags >> 6n) !== 1n || (flags & 2n) !== 0n || (descriptor & 143n) !== 0n || sizeCode < 4n) {
    return failure(DecodeError.InvalidHeader);
  }
  const checksum = descriptorChecksum(input, 4n as UdonInt, descriptorLength);
  if (checksum === undefined) return failure(DecodeError.Truncated);
  if (checksum !== expectedChecksum) return failure(DecodeError.HeaderChecksum);
  let declaredSize = -1;
  if ((flags & 8n) !== 0n) {
    const low = readLittleEndian32(input, 6n as UdonInt);
    const high = readLittleEndian32(input, 10n as UdonInt);
    if (low === undefined || high === undefined) return failure(DecodeError.Truncated);
    declaredSize = high === 0 ? low : -2;
  }
  const blockLimit = (1n << (8n + 2n * sizeCode)) as UdonInt;
  return new FrameDecoder(input, Number(checksumPosition) + 1, outputCapacity, Number(blockLimit),
    (flags & 32n) !== 0n, (flags & 16n) !== 0n, (flags & 4n) !== 0n, declaredSize).run();
}
