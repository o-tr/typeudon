export class SyncableTypeGuards {
  static isSyncable(value: unknown): boolean {
    if (value === null || value === undefined) {
      return false;
    }

    const type = typeof value;

    if (
      type === "string" ||
      type === "number" ||
      type === "bigint" ||
      type === "boolean"
    ) {
      return true;
    }

    if (Array.isArray(value)) {
      if (value.length === 0) {
        return true;
      }
      const firstType = typeof value[0];
      return (
        firstType === "string" ||
        firstType === "number" ||
        firstType === "bigint" ||
        firstType === "boolean"
      );
    }

    if (value instanceof Uint8Array) {
      return true;
    }

    return false;
  }
}
