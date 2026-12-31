import { compilerPathProblem, nativeRealpath } from "./compiler_path.js";
import { isUInt32 } from "./numeric_domain.js";
import { isProtocolString } from "./protocol_text.js";

export const LEGACY_BATCH_SCHEMA_VERSION = "typeudon-batch/v1" as const;
export const BATCH_RECEIPT_SCHEMA_VERSION = "typeudon-batch/v2" as const;

interface ReceiptManifest {
  readonly outputs: readonly {
    readonly source: string;
    readonly className: string;
    readonly specializes?: string;
  }[];
  readonly skipped: readonly string[];
  readonly receipt?: unknown;
  readonly receiptError?: unknown;
}

type Origin = { kind: "initial" | "derived"; ordinal: number };
type Disposition =
  | { kind: "alias" | "published" | "helper"; value: number }
  | { kind: "bundled"; value: { outputs: number[]; skip: number } }
  | { kind: "specialized"; value: { variants: number[]; skip: number | null } };
interface Entry {
  source: string;
  disposition: Disposition;
}
interface Derived {
  source: string;
  program: string;
  identity: string;
}
interface Locations {
  root: number[];
  bundles: number[];
  skip?: number;
}

class InvalidReceipt extends Error {}

function requireReceipt(condition: unknown): asserts condition {
  if (!condition) throw new InvalidReceipt();
}

function fields(
  value: unknown,
  keys: readonly string[],
): Record<string, unknown> {
  requireReceipt(
    typeof value === "object" && value !== null && !Array.isArray(value),
  );
  const record = value as Record<string, unknown>;
  requireReceipt(
    Object.keys(record).length === keys.length &&
      keys.every((key) => Object.hasOwn(record, key)),
  );
  return record;
}

function array(value: unknown): unknown[] {
  requireReceipt(Array.isArray(value));
  return value;
}

function ordinal(value: unknown, count: number): number {
  requireReceipt(isUInt32(value) && value < count);
  return value;
}

function itemAt<T>(values: readonly T[], index: number): T {
  const value = values[index];
  requireReceipt(value !== undefined);
  return value;
}

function string(value: unknown): string {
  requireReceipt(isProtocolString(value) && value.length > 0);
  return value;
}

function ordinals(value: unknown, count: number): number[] {
  return array(value).map((item) => ordinal(item, count));
}

function origin(
  value: unknown,
  entryCount: number,
  derivedCount: number,
): Origin {
  const record = fields(value, ["kind", "ordinal"]);
  const kind = record.kind;
  requireReceipt(kind === "initial" || kind === "derived");
  return {
    kind,
    ordinal: ordinal(
      record.ordinal,
      kind === "initial" ? entryCount : derivedCount,
    ),
  };
}

function originKey(value: Origin): string {
  return `${value.kind}:${value.ordinal}`;
}

function originOrder(left: Origin, right: Origin): number {
  if (left.kind !== right.kind) return left.kind === "initial" ? -1 : 1;
  return left.ordinal - right.ordinal;
}

function disposition(
  value: unknown,
  entryCount: number,
  derivedCount: number,
  outputCount: number,
  skipCount: number,
): Disposition {
  const record = fields(value, ["kind", "value"]);
  switch (record.kind) {
    case "alias":
      return { kind: "alias", value: ordinal(record.value, entryCount) };
    case "published":
      return { kind: "published", value: ordinal(record.value, outputCount) };
    case "helper":
      return { kind: "helper", value: ordinal(record.value, skipCount) };
    case "bundled": {
      const value = fields(record.value, ["outputs", "skip"]);
      const outputs = ordinals(value.outputs, outputCount);
      requireReceipt(outputs.length > 0);
      return {
        kind: "bundled",
        value: { outputs, skip: ordinal(value.skip, skipCount) },
      };
    }
    case "specialized": {
      const value = fields(record.value, ["variants", "skip"]);
      const variants = ordinals(value.variants, derivedCount);
      requireReceipt(variants.length > 0);
      return {
        kind: "specialized",
        value: {
          variants,
          skip: value.skip === null ? null : ordinal(value.skip, skipCount),
        },
      };
    }
    // Unresolved is a valid producer failure disposition, never a complete success.
    default:
      throw new InvalidReceipt();
  }
}

function arrayEqual(
  left: readonly number[],
  right: readonly number[],
): boolean {
  return (
    left.length === right.length &&
    left.every((item, index) => item === right[index])
  );
}

/** Authenticate native path names once per distinct raw spelling, never lexical normalization. */
class SourceIdentities {
  private readonly native = new Map<string, string>();

  of(source: string): string {
    const cached = this.native.get(source);
    if (cached !== undefined) return cached;
    requireReceipt(
      compilerPathProblem(source, "Receipt source", "absolute-directory") ===
        undefined,
    );
    let identity: string;
    try {
      identity = nativeRealpath(source).toString("hex");
    } catch {
      throw new InvalidReceipt();
    }
    this.native.set(source, identity);
    return identity;
  }
}

function entriesOf(
  input: unknown[],
  sources: readonly string[],
  derivedCount: number,
  outputCount: number,
  skipCount: number,
  identities: SourceIdentities,
): Entry[] {
  requireReceipt(input.length === sources.length);
  const first = new Map<string, number>();
  return input.map((value, index) => {
    const row = fields(value, ["ordinal", "source", "disposition"]);
    requireReceipt(
      ordinal(row.ordinal, input.length) === index &&
        row.source === sources[index],
    );
    const source = string(row.source);
    const entry = disposition(
      row.disposition,
      input.length,
      derivedCount,
      outputCount,
      skipCount,
    );
    const identity = identities.of(source);
    const primary = first.get(identity);
    if (primary === undefined) {
      requireReceipt(entry.kind !== "alias");
      first.set(identity, index);
    } else {
      requireReceipt(entry.kind === "alias" && entry.value === primary);
    }
    return { source, disposition: entry };
  });
}

function compiledInitial(entry: Entry): boolean {
  const disposition = entry.disposition;
  return (
    disposition.kind === "published" ||
    disposition.kind === "bundled" ||
    (disposition.kind === "specialized" && disposition.value.skip !== null)
  );
}

function derivedOf(
  input: unknown[],
  entries: readonly Entry[],
  identities: SourceIdentities,
): Derived[] {
  const programs = new Set<string>();
  const validRequester = (requester: Origin) =>
    requester.kind === "derived" ||
    compiledInitial(itemAt(entries, requester.ordinal));
  return input.map((value, index) => {
    const row = fields(value, [
      "ordinal",
      "source",
      "program",
      "firstRequester",
      "requesters",
    ]);
    requireReceipt(ordinal(row.ordinal, input.length) === index);
    const source = string(row.source);
    const program = string(row.program);
    requireReceipt(!programs.has(program));
    programs.add(program);
    const first = origin(row.firstRequester, entries.length, input.length);
    requireReceipt(
      validRequester(first) &&
        (first.kind === "initial" || first.ordinal < index),
    );
    const requesters = array(row.requesters).map((item) =>
      origin(item, entries.length, input.length),
    );
    let previous: Origin | undefined;
    let includesFirst = false;
    for (const requester of requesters) {
      requireReceipt(
        validRequester(requester) &&
          (previous === undefined || originOrder(previous, requester) < 0),
      );
      if (originOrder(first, requester) === 0) includesFirst = true;
      previous = requester;
    }
    requireReceipt(includesFirst);
    return { source, program, identity: identities.of(source) };
  });
}

function location(map: Map<string, Locations>, origin: Origin): Locations {
  const key = originKey(origin);
  let found = map.get(key);
  if (found === undefined) {
    found = { root: [], bundles: [] };
    map.set(key, found);
  }
  return found;
}

function committedLocations(
  input: unknown[],
  outputs: ReceiptManifest["outputs"],
  entries: readonly Entry[],
  derived: readonly Derived[],
  locations: Map<string, Locations>,
): void {
  requireReceipt(input.length === outputs.length);
  for (const [index, value] of input.entries()) {
    const row = fields(value, ["output", "root", "children"]);
    requireReceipt(ordinal(row.output, outputs.length) === index);
    const root = origin(row.root, entries.length, derived.length);
    const output = itemAt(outputs, index);
    const at = location(locations, root);
    requireReceipt(at.root.length === 0 && at.bundles.length === 0);
    if (root.kind === "initial") {
      const entry = itemAt(entries, root.ordinal);
      requireReceipt(
        entry.disposition.kind === "published" &&
          output.source === entry.source &&
          output.specializes === undefined,
      );
    } else {
      const program = itemAt(derived, root.ordinal);
      requireReceipt(
        output.source === program.source &&
          output.className === program.program &&
          isProtocolString(output.specializes) &&
          output.specializes.length > 0,
      );
    }
    at.root.push(index);
    const children = new Set<string>([originKey(root)]);
    for (const value of array(row.children)) {
      const child = origin(value, entries.length, derived.length);
      const key = originKey(child);
      requireReceipt(!children.has(key));
      children.add(key);
      if (child.kind === "initial")
        requireReceipt(
          itemAt(entries, child.ordinal).disposition.kind === "bundled",
        );
      const childAt = location(locations, child);
      requireReceipt(childAt.root.length === 0);
      childAt.bundles.push(index);
    }
  }
}

function skippedLocations(
  input: unknown[],
  skipped: readonly string[],
  entries: readonly Entry[],
  derivedCount: number,
  locations: Map<string, Locations>,
): void {
  requireReceipt(input.length === skipped.length);
  for (const [index, value] of input.entries()) {
    const row = fields(value, ["skip", "origin"]);
    requireReceipt(ordinal(row.skip, skipped.length) === index);
    const owner = origin(row.origin, entries.length, derivedCount);
    requireReceipt(
      owner.kind === "initial" &&
        itemAt(entries, owner.ordinal).source === itemAt(skipped, index),
    );
    const at = location(locations, owner);
    requireReceipt(at.skip === undefined);
    at.skip = index;
  }
}

function verifyDispositions(
  entries: readonly Entry[],
  derived: readonly Derived[],
  identities: SourceIdentities,
  locations: Map<string, Locations>,
): void {
  const variants = new Map<string, number[]>();
  for (const [ordinal, item] of derived.entries()) {
    const at = locations.get(originKey({ kind: "derived", ordinal }));
    if (at === undefined || (at.root.length === 0 && at.bundles.length === 0))
      continue;
    let group = variants.get(item.identity);
    if (group === undefined) {
      group = [];
      variants.set(item.identity, group);
    }
    group.push(ordinal);
  }
  for (const [ordinal, entry] of entries.entries()) {
    const at = locations.get(originKey({ kind: "initial", ordinal })) ?? {
      root: [],
      bundles: [],
    };
    const d = entry.disposition;
    const noRoot = at.root.length === 0;
    const noBundle = at.bundles.length === 0;
    switch (d.kind) {
      case "alias":
        requireReceipt(noRoot && noBundle && at.skip === undefined);
        break;
      case "published":
        requireReceipt(
          arrayEqual(at.root, [d.value]) && noBundle && at.skip === undefined,
        );
        break;
      case "helper":
        requireReceipt(noRoot && noBundle && at.skip === d.value);
        break;
      case "bundled":
        requireReceipt(
          noRoot &&
            arrayEqual(at.bundles, d.value.outputs) &&
            at.skip === d.value.skip,
        );
        break;
      case "specialized":
        requireReceipt(
          noRoot &&
            noBundle &&
            at.skip === (d.value.skip ?? undefined) &&
            arrayEqual(
              variants.get(identities.of(entry.source)) ?? [],
              d.value.variants,
            ),
        );
        break;
    }
  }
}

/** Validate the producer's complete graph against the exact submitted sources and
 * already authenticated artifact manifest. No inference from output cardinality,
 * names, or partial v1 evidence; the TASM digest authenticates the producer's bundle. */
export function hasCompleteBatchReceipt(
  manifest: ReceiptManifest,
  sources: readonly string[],
): boolean {
  try {
    const receipt = fields(manifest.receipt, [
      "complete",
      "entries",
      "derived",
      "committed",
      "skipped",
    ]);
    // The producer's encoding error and a complete serialized receipt are mutually exclusive.
    requireReceipt(
      receipt.complete === true && !Object.hasOwn(manifest, "receiptError"),
    );
    const identities = new SourceIdentities();
    const rawDerived = array(receipt.derived);
    const entries = entriesOf(
      array(receipt.entries),
      sources,
      rawDerived.length,
      manifest.outputs.length,
      manifest.skipped.length,
      identities,
    );
    const derived = derivedOf(rawDerived, entries, identities);
    const locations = new Map<string, Locations>();
    committedLocations(
      array(receipt.committed),
      manifest.outputs,
      entries,
      derived,
      locations,
    );
    skippedLocations(
      array(receipt.skipped),
      manifest.skipped,
      entries,
      derived.length,
      locations,
    );
    verifyDispositions(entries, derived, identities, locations);
    return true;
  } catch (error) {
    if (error instanceof InvalidReceipt) return false;
    throw error;
  }
}
