import { Convert, SystemByteArray } from "@ootr/typeudon/stubs/SystemTypes";
import { type UdonInt } from "@ootr/typeudon/stubs/UdonTypes";

// Format reference: https://github.com/Cyan4973/xxHash/blob/b8fc6ca8e3a140d23f0eaad57897434d40740bce/doc/xxhash_spec.md
// Signed native lanes retain XXH32's modulo-2^32 arithmetic without Number conversions.
function readLane(input: Uint8Array, position: UdonInt): UdonInt {
  const a = Convert.ToInt32(SystemByteArray.Get(input, position));
  const b = Convert.ToInt32(SystemByteArray.Get(input, (position + 1n) as UdonInt));
  const c = Convert.ToInt32(SystemByteArray.Get(input, (position + 2n) as UdonInt));
  const d = Convert.ToInt32(SystemByteArray.Get(input, (position + 3n) as UdonInt));
  return (a | (b << 8n) | (c << 16n) | (d << 24n)) as UdonInt;
}

export function readLittleEndian32(input: Uint8Array, position: UdonInt): number | undefined {
  if (position < 0n || position > SystemByteArray.Length(input) - 4n) return undefined;
  const lane = Number(readLane(input, position));
  return lane < 0 ? lane + 4294967296 : lane;
}

export function xxhash32(input: Uint8Array, start: UdonInt, length: UdonInt): UdonInt | undefined {
  if (length < 0n || start < 0n || start > SystemByteArray.Length(input) - length) return undefined;
  const prime1 = -1640531535n as UdonInt;
  const prime2 = -2048144777n as UdonInt;
  const prime3 = -1028477379n as UdonInt;
  const prime4 = 668265263n as UdonInt;
  const prime5 = 374761393n as UdonInt;
  let hash = (prime5 + length) as UdonInt;
  let position = start;
  const end = (start + length) as UdonInt;
  if (length >= 16n) {
    let a = (prime1 + prime2) as UdonInt, b = prime2, c = 0n as UdonInt, d = (-prime1) as UdonInt;
    while (position <= end - 16n) {
      a = (a + readLane(input, position) * prime2) as UdonInt;
      b = (b + readLane(input, (position + 4n) as UdonInt) * prime2) as UdonInt;
      c = (c + readLane(input, (position + 8n) as UdonInt) * prime2) as UdonInt;
      d = (d + readLane(input, (position + 12n) as UdonInt) * prime2) as UdonInt;
      a = (((a << 13n) | ((a >> 19n) & 8191n)) * prime1) as UdonInt;
      b = (((b << 13n) | ((b >> 19n) & 8191n)) * prime1) as UdonInt;
      c = (((c << 13n) | ((c >> 19n) & 8191n)) * prime1) as UdonInt;
      d = (((d << 13n) | ((d >> 19n) & 8191n)) * prime1) as UdonInt;
      position = (position + 16n) as UdonInt;
    }
    hash = (((a << 1n) | ((a >> 31n) & 1n)) + ((b << 7n) | ((b >> 25n) & 127n)) +
      ((c << 12n) | ((c >> 20n) & 4095n)) + ((d << 18n) | ((d >> 14n) & 262143n)) + length) as UdonInt;
  }
  while (position <= end - 4n) {
    hash = (hash + readLane(input, position) * prime3) as UdonInt;
    hash = (((hash << 17n) | ((hash >> 15n) & 131071n)) * prime4) as UdonInt;
    position = (position + 4n) as UdonInt;
  }
  while (position < end) {
    const byte = Convert.ToInt32(SystemByteArray.Get(input, position));
    hash = (hash + byte * prime5) as UdonInt;
    hash = (((hash << 11n) | ((hash >> 21n) & 2047n)) * prime1) as UdonInt;
    position = (position + 1n) as UdonInt;
  }
  hash = (hash ^ ((hash >> 15n) & 131071n)) as UdonInt;
  hash = (hash * prime2) as UdonInt;
  hash = (hash ^ ((hash >> 13n) & 524287n)) as UdonInt;
  hash = (hash * prime3) as UdonInt;
  hash = (hash ^ ((hash >> 16n) & 65535n)) as UdonInt;
  return hash;
}

export function descriptorChecksum(input: Uint8Array, start: UdonInt, length: UdonInt): UdonInt | undefined {
  const hash = xxhash32(input, start, length);
  return hash === undefined ? undefined : ((hash >> 8n) & 255n) as UdonInt;
}
