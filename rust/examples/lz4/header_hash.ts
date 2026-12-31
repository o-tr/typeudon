// Format reference: https://github.com/Cyan4973/xxHash/blob/b8fc6ca8e3a140d23f0eaad57897434d40740bce/doc/xxhash_spec.md
// Integer operations specified by XXH32.
export function readLittleEndian32(input: Uint8Array, position: number): number | undefined {
  const a = input[position];
  const b = input[position + 1];
  const c = input[position + 2];
  const d = input[position + 3];
  if (a === undefined || b === undefined || c === undefined || d === undefined) return undefined;
  return (a | (b << 8) | (c << 16) | (d << 24)) >>> 0;
}

function rotateLeft(value: number, count: number): number {
  return ((value << count) | (value >>> (32 - count))) >>> 0;
}

export function xxhash32(input: Uint8Array, start: number, length: number): number | undefined {
  if (length < 0 || start < 0 || start > input.length - length) return undefined;
  const prime1 = 0x9e3779b1;
  const prime2 = 0x85ebca77;
  const prime3 = 0xc2b2ae3d;
  const prime4 = 0x27d4eb2f;
  const prime5 = 0x165667b1;
  let hash = (prime5 + length) >>> 0;
  let position = start;
  const end = start + length;
  if (length >= 16) {
    let a = (prime1 + prime2) >>> 0, b = prime2, c = 0, d = (-prime1) >>> 0;
    while (position <= end - 16) {
      const x = readLittleEndian32(input, position);
      const y = readLittleEndian32(input, position + 4);
      const z = readLittleEndian32(input, position + 8);
      const w = readLittleEndian32(input, position + 12);
      if (x === undefined || y === undefined || z === undefined || w === undefined) return undefined;
      a = Math.imul(rotateLeft((a + Math.imul(x, prime2)) >>> 0, 13), prime1) >>> 0;
      b = Math.imul(rotateLeft((b + Math.imul(y, prime2)) >>> 0, 13), prime1) >>> 0;
      c = Math.imul(rotateLeft((c + Math.imul(z, prime2)) >>> 0, 13), prime1) >>> 0;
      d = Math.imul(rotateLeft((d + Math.imul(w, prime2)) >>> 0, 13), prime1) >>> 0;
      position += 16;
    }
    hash = (rotateLeft(a, 1) + rotateLeft(b, 7) + rotateLeft(c, 12) + rotateLeft(d, 18) + length) >>> 0;
  }
  while (position <= end - 4) {
    const lane = readLittleEndian32(input, position);
    if (lane === undefined) return undefined;
    hash = (hash + Math.imul(lane, prime3)) >>> 0;
    hash = Math.imul(rotateLeft(hash, 17), prime4) >>> 0;
    position += 4;
  }
  while (position < end) {
    const byte = input[position];
    if (byte === undefined) return undefined;
    hash = (hash + Math.imul(byte, prime5)) >>> 0;
    hash = Math.imul(rotateLeft(hash, 11), prime1) >>> 0;
    position += 1;
  }
  hash ^= hash >>> 15;
  hash = Math.imul(hash, prime2) >>> 0;
  hash ^= hash >>> 13;
  hash = Math.imul(hash, prime3) >>> 0;
  hash ^= hash >>> 16;
  return hash >>> 0;
}

export function descriptorChecksum(input: Uint8Array, start: number, length: number): number | undefined {
  const hash = xxhash32(input, start, length);
  return hash === undefined ? undefined : (hash >>> 8) & 255;
}
