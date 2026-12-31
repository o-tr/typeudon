export const UdonStatic: ClassDecorator = () => undefined;
export const UdonExport: MethodDecorator = () => undefined;
/**
 * Bare strings name extern members unless they match full-signature syntax.
 * Use `{ name: ... }` or `{ signature: ... }` to disambiguate.
 */
export function UdonExtern(
  _options?: string | { name?: string; signature?: string },
): MethodDecorator & PropertyDecorator {
  return () => undefined;
}

export function UdonBehaviour(_options?: {
  syncMode?: "None" | "Continuous" | "Manual";
  /** The C# namespace of the U# stub the importer generates; a literal of dot-separated identifiers. */
  namespace?: string;
}): ClassDecorator {
  return () => undefined;
}

export function UdonSynced(
  _mode?: "None" | "Linear" | "Smooth",
): PropertyDecorator {
  return () => undefined;
}
/**
 * Marks a `private readonly` field initialized with `new Class()` of a project behaviour class: the
 * Unity importer attaches that behaviour as a component of the owner and fills the field with it.
 */
export const SubBehaviour: PropertyDecorator = () => undefined;
/**
 * Marks a `private readonly` field of a sub-behaviour that the Unity importer fills with the owner's
 * behaviour, the one whose `@SubBehaviour` field holds this child: `@Owner private readonly parent!: Parent | null;`.
 */
export const Owner: PropertyDecorator = () => undefined;
export const SerializeField: PropertyDecorator & ParameterDecorator = () =>
  undefined;

export function UdonStub(target: (...args: never[]) => unknown): void;
export function UdonStub(typePath?: string): ClassDecorator;

export function UdonStub(
  arg?: string | ((...args: never[]) => unknown),
): ClassDecorator | undefined {
  if (typeof arg === "function") {
    return;
  }
  return () => undefined;
}
