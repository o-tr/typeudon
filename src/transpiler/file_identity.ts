export type FileIdentity = {
  dev: number | bigint;
  ino: number | bigint;
};

export function sameFileIdentity(
  left: FileIdentity,
  right: FileIdentity,
): boolean {
  return left.dev === right.dev && left.ino === right.ino;
}
