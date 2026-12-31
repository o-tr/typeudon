// Written from the LZ4 frame/block format requirements:
// https://github.com/lz4/lz4/tree/a9c0521b1f6276f5dbdc48c00e0239d595a7af3b/doc
// ../lz4-native was derived from this file. The author had read UdonLZ4 and lz4js the same day, and only the structure the
// format fixes is shared; independence from them is not established, so the BSD-2-Clause and ISC notices in ../lz4-native/LICENSE.udonlz4 are credited here too.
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

  private readByte(end: number): number | undefined {
    if (this.position >= end) return undefined;
    const value = this.input[this.position];
    this.position += 1;
    return value;
  }

  private readLength(initial: number, end: number): number | undefined {
    let length = initial;
    if (initial === 15) {
      while (true) {
        const extension = this.readByte(end);
        if (extension === undefined) return undefined;
        length += extension;
        if (extension !== 255) break;
      }
    }
    return length;
  }

  private rawBlock(end: number): DecodeError {
    if (end - this.position > this.output.length - this.written) return DecodeError.OutputCapacity;
    while (this.position < end) {
      const byte = this.readByte(end);
      if (byte === undefined) return DecodeError.Truncated;
      this.output[this.written] = byte;
      this.written += 1;
    }
    return DecodeError.None;
  }

  private compressedBlock(end: number): DecodeError {
    const blockStart = this.written;
    const historyStart = this.independent ? blockStart : 0;
    let hadMatch = false;
    let lastMatchStart = blockStart;
    while (this.position < end) {
      const token = this.readByte(end);
      if (token === undefined) return DecodeError.Truncated;
      const literalLength = this.readLength(token >>> 4, end);
      if (literalLength === undefined || literalLength > end - this.position) return DecodeError.Truncated;
      if (literalLength > this.blockLimit - (this.written - blockStart)) return DecodeError.InvalidBlockSize;
      if (literalLength > this.output.length - this.written) return DecodeError.OutputCapacity;
      for (let i = 0; i < literalLength; i += 1) {
        const byte = this.readByte(end);
        if (byte === undefined) return DecodeError.Truncated;
        this.output[this.written] = byte;
        this.written += 1;
      }
      if (this.position === end) {
        if (hadMatch && (literalLength < 5 || this.written - lastMatchStart < 12)) return DecodeError.InvalidBlock;
        return DecodeError.None;
      }
      const low = this.readByte(end);
      const high = this.readByte(end);
      if (low === undefined || high === undefined) return DecodeError.Truncated;
      const offset = low | (high << 8);
      if (offset === 0 || offset > this.written - historyStart) return DecodeError.InvalidOffset;
      const matchExtra = this.readLength(token & 15, end);
      if (matchExtra === undefined) return DecodeError.Truncated;
      const matchLength = matchExtra + 4;
      if (matchLength > this.blockLimit - (this.written - blockStart)) return DecodeError.InvalidBlockSize;
      if (matchLength > this.output.length - this.written) return DecodeError.OutputCapacity;
      hadMatch = true;
      lastMatchStart = this.written;
      // Forward byte copies intentionally let a match read its own earlier
      // output. A snapshot or memmove would change overlapping LZ4 matches.
      for (let i = 0; i < matchLength; i += 1) {
        const byte = this.output[this.written - offset];
        if (byte === undefined) return DecodeError.InvalidOffset;
        this.output[this.written] = byte;
        this.written += 1;
      }
    }
    return DecodeError.InvalidBlock;
  }

  private finish(): DecodeResult {
    if (this.declaredSize !== -1 && this.declaredSize !== this.written) return failure(DecodeError.InvalidBlock);
    if (this.position !== this.input.length) {
      const nextMagic = readLittleEndian32(this.input, this.position);
      if (nextMagic !== undefined && (nextMagic === 0x184d2204 || isSkippable(nextMagic))) {
        return failure(DecodeError.UnsupportedFeature);
      }
      return failure(DecodeError.TrailingData);
    }
    const data = new Uint8Array(this.written);
    for (let i = 0; i < this.written; i += 1) {
      const byte = this.output[i];
      if (byte === undefined) return failure(DecodeError.InvalidBlock);
      data[i] = byte;
    }
    return new DecodeResult(DecodeError.None, data);
  }

  run(): DecodeResult {
    while (true) {
      const header = readLittleEndian32(this.input, this.position);
      if (header === undefined) return failure(DecodeError.Truncated);
      this.position += 4;
      if (header === 0) {
        if (this.contentChecksum) {
          const expected = readLittleEndian32(this.input, this.position);
          if (expected === undefined) return failure(DecodeError.Truncated);
          if (xxhash32(this.output, 0, this.written) !== expected) return failure(DecodeError.InvalidBlock);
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
        const expected = readLittleEndian32(this.input, this.position);
        if (expected === undefined) return failure(DecodeError.Truncated);
        if (xxhash32(this.input, end - size, size) !== expected) return failure(DecodeError.InvalidBlock);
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
  return new FrameDecoder(input, checksumPosition + 1, outputCapacity, blockLimit,
    (flags & 0x20) !== 0, (flags & 0x10) !== 0, (flags & 0x04) !== 0, declaredSize).run();
}
