import type { RuntimeTarget } from "./RuntimeTarget.js";
import * as textbook from "./TextbookMath.js";
import * as vectors from "./TextbookVector.js";

/** Three or four binary32 lanes of a vector or quaternion. */
export type Lanes3 = readonly [number, number, number];
export type Lanes4 = [number, number, number, number];
export type Lanes = readonly number[];

/** The `Mathf` members a registered backend may answer in its own rounding, plus `Approximately`. */
export type MathfRuleName =
  | "lerpUnclamped"
  | "lerp"
  | "inverseLerp"
  | "smoothStep"
  | "repeat"
  | "pingPong"
  | "deltaAngle"
  | "lerpAngle"
  | "moveTowardsAngle"
  | "approximately";

/** The sequence a generator answers once `Random.InitState` seeded it. */
export interface UnityRandomGenerator {
  readonly isUndetermined: boolean;
  value(): number;
  rangeFloat(min: number, max: number): number;
  rangeInt(min: number, max: number): number;
  insideUnitCircle(): [number, number];
  onUnitSphere(): [number, number, number];
  insideUnitSphere(): [number, number, number];
  rotation(): [number, number, number, number];
  rotationUniform(): [number, number, number, number];
}

/**
 * The Unity members whose Node answer cannot come from the language definition or from a published
 * formula. The package ships none of them: a project that runs Unity-calling code in Node supplies its
 * own table with {@link registerUnityBackend}. Every argument is already rounded to binary32.
 */
export interface UnityBackend {
  perlinNoise(x: number, y: number): number;
  gammaToLinearSpace(value: number): number;
  linearToGammaSpace(value: number): number;
  hsvToRgb(
    target: RuntimeTarget,
    h: number,
    s: number,
    v: number,
    hdr: boolean,
  ): [number, number, number];
  fromToRotationOf(from: Lanes3, to: Lanes3): Lanes4;
  lookRotationOf(forward: Lanes3, up?: Lanes3): Lanes4;
  createRandomGenerator(seed: number): UnityRandomGenerator;
  sqrMagnitudeOf(lanes: Lanes): number;
  magnitudeOf(lanes: Lanes): number;
  normalizedOf(lanes: Lanes): number[];
  dotOf(a: Lanes, b: Lanes, refuse: () => Error): number;
  distanceOf(a: Lanes, b: Lanes): number;
  lerpOf(a: Lanes, b: Lanes, t: number, clamped: boolean): number[];
  crossOf(a: Lanes, b: Lanes): number[];
  reflectOf(incoming: Lanes, normal: Lanes, refuse: () => Error): number[];
  moveTowardsOf(current: Lanes, target: Lanes, maxDelta: number): number[];
  angleOf(a: Lanes, b: Lanes): number;
  clampMagnitudeOf(v: Lanes, maxLength: number): number[];
  projectOf(v: Lanes, normal: Lanes): number[];
  projectOnPlaneOf(v: Lanes, planeNormal: Lanes): number[];
  signedAngleOf(a: Lanes, b: Lanes, axis: Lanes | undefined): number;
  /** A `Mathf` member of binary32 arguments; `approximately` answers 1 or 0. */
  mathfRuleOf(
    name: MathfRuleName,
    target: RuntimeTarget,
    args: readonly number[],
  ): number;
  quaternionEulerOf(x: number, y: number, z: number): Lanes4;
  quaternionDotOf(a: Lanes4, b: Lanes4, target: RuntimeTarget): number;
  quaternionAngleOf(a: Lanes4, b: Lanes4, target: RuntimeTarget): number;
  quaternionNormalizeOf(q: Lanes4, target: RuntimeTarget): Lanes4;
  quaternionLerpOf(
    a: Lanes4,
    b: Lanes4,
    t: number,
    clamped: boolean,
    target: RuntimeTarget,
  ): Lanes4;
  rotateVectorOf(q: Lanes4, v: Lanes3, target: RuntimeTarget): Lanes3;
  colorLerpUnclampedOf(a: Lanes, b: Lanes, t: number): Lanes4;
  colorGrayscaleOf(color: Lanes): number;
  vector3ToStringOf(lanes: Lanes): string;
}

/** A member answered by no registered backend; never replaced by an approximation. */
export class UnsupportedLocallyError extends Error {
  constructor(message: string) {
    super(message);
    // The name tells a refusal from an error a program throws itself.
    this.name = "UndocumentedMember";
  }
}

let registered: Partial<UnityBackend> = {};

/** Replaces the registered table; `undefined` clears it. Nothing registers itself on import. */
export function registerUnityBackend(
  backend: Partial<UnityBackend> | undefined,
): void {
  registered = backend ?? {};
}

/** Whether a registered backend supplies the member rather than the public textbook default. */
export function hasRegisteredUnityBackendMember(
  name: keyof UnityBackend,
): boolean {
  return registered[name] !== undefined;
}

/**
 * The members with a textbook definition answer from it when no backend is registered. They promise the
 * mathematics, not Unity's last-bit results; a registered backend overrides them.
 */
const textbookDefaults: Partial<UnityBackend> = {
  // The public documentation gives no tolerance for `Approximately`, so it has no textbook answer.
  mathfRuleOf: (name, target, args) => {
    if (name === "approximately") {
      throw new UnsupportedLocallyError(
        "Mathf.Approximately is not supported locally: register an implementation with registerUnityBackend",
      );
    }
    return textbook.mathfRuleOf(name, target, args);
  },
  quaternionEulerOf: textbook.quaternionEulerOf,
  quaternionDotOf: textbook.quaternionDotOf,
  quaternionAngleOf: textbook.quaternionAngleOf,
  quaternionNormalizeOf: textbook.quaternionNormalizeOf,
  quaternionLerpOf: textbook.quaternionLerpOf,
  rotateVectorOf: textbook.rotateVectorOf,
  colorLerpUnclampedOf: textbook.colorLerpUnclampedOf,
  colorGrayscaleOf: textbook.colorGrayscaleOf,
  sqrMagnitudeOf: vectors.sqrMagnitudeOf,
  magnitudeOf: vectors.magnitudeOf,
  normalizedOf: vectors.normalizedOf,
  dotOf: vectors.dotOf,
  distanceOf: vectors.distanceOf,
  lerpOf: vectors.lerpOf,
  crossOf: vectors.crossOf,
  reflectOf: vectors.reflectOf,
  moveTowardsOf: vectors.moveTowardsOf,
  angleOf: vectors.angleOf,
  clampMagnitudeOf: vectors.clampMagnitudeOf,
  projectOf: vectors.projectOf,
  projectOnPlaneOf: vectors.projectOnPlaneOf,
  signedAngleOf: vectors.signedAngleOf,
};

function member<K extends keyof UnityBackend>(name: K): UnityBackend[K] {
  const found = registered[name] ?? textbookDefaults[name];
  if (found === undefined) {
    throw new UnsupportedLocallyError(
      `${name} is not supported locally: register an implementation with registerUnityBackend`,
    );
  }
  return found;
}

export const perlinNoise: UnityBackend["perlinNoise"] = (...a) =>
  member("perlinNoise")(...a);
export const gammaToLinearSpace: UnityBackend["gammaToLinearSpace"] = (...a) =>
  member("gammaToLinearSpace")(...a);
export const linearToGammaSpace: UnityBackend["linearToGammaSpace"] = (...a) =>
  member("linearToGammaSpace")(...a);
export const hsvToRgb: UnityBackend["hsvToRgb"] = (...a) =>
  member("hsvToRgb")(...a);
export const fromToRotationOf: UnityBackend["fromToRotationOf"] = (...a) =>
  member("fromToRotationOf")(...a);
export const lookRotationOf: UnityBackend["lookRotationOf"] = (...a) =>
  member("lookRotationOf")(...a);
export const createRandomGenerator: UnityBackend["createRandomGenerator"] = (
  ...a
) => member("createRandomGenerator")(...a);
export const sqrMagnitudeOf: UnityBackend["sqrMagnitudeOf"] = (...a) =>
  member("sqrMagnitudeOf")(...a);
export const magnitudeOf: UnityBackend["magnitudeOf"] = (...a) =>
  member("magnitudeOf")(...a);
export const normalizedOf: UnityBackend["normalizedOf"] = (...a) =>
  member("normalizedOf")(...a);
export const dotOf: UnityBackend["dotOf"] = (...a) => member("dotOf")(...a);
export const distanceOf: UnityBackend["distanceOf"] = (...a) =>
  member("distanceOf")(...a);
export const lerpOf: UnityBackend["lerpOf"] = (...a) => member("lerpOf")(...a);
export const crossOf: UnityBackend["crossOf"] = (...a) =>
  member("crossOf")(...a);
export const reflectOf: UnityBackend["reflectOf"] = (...a) =>
  member("reflectOf")(...a);
export const moveTowardsOf: UnityBackend["moveTowardsOf"] = (...a) =>
  member("moveTowardsOf")(...a);
export const angleOf: UnityBackend["angleOf"] = (...a) =>
  member("angleOf")(...a);
export const clampMagnitudeOf: UnityBackend["clampMagnitudeOf"] = (...a) =>
  member("clampMagnitudeOf")(...a);
export const projectOf: UnityBackend["projectOf"] = (...a) =>
  member("projectOf")(...a);
export const projectOnPlaneOf: UnityBackend["projectOnPlaneOf"] = (...a) =>
  member("projectOnPlaneOf")(...a);
export const signedAngleOf: UnityBackend["signedAngleOf"] = (...a) =>
  member("signedAngleOf")(...a);
export const mathfRuleOf: UnityBackend["mathfRuleOf"] = (...a) =>
  member("mathfRuleOf")(...a);
export const quaternionEulerOf: UnityBackend["quaternionEulerOf"] = (...a) =>
  member("quaternionEulerOf")(...a);
export const quaternionDotOf: UnityBackend["quaternionDotOf"] = (...a) =>
  member("quaternionDotOf")(...a);
export const quaternionAngleOf: UnityBackend["quaternionAngleOf"] = (...a) =>
  member("quaternionAngleOf")(...a);
export const quaternionNormalizeOf: UnityBackend["quaternionNormalizeOf"] = (
  ...a
) => member("quaternionNormalizeOf")(...a);
export const quaternionLerpOf: UnityBackend["quaternionLerpOf"] = (...a) =>
  member("quaternionLerpOf")(...a);
export const rotateVectorOf: UnityBackend["rotateVectorOf"] = (...a) =>
  member("rotateVectorOf")(...a);
export const colorLerpUnclampedOf: UnityBackend["colorLerpUnclampedOf"] = (
  ...a
) => member("colorLerpUnclampedOf")(...a);
export const colorGrayscaleOf: UnityBackend["colorGrayscaleOf"] = (...a) =>
  member("colorGrayscaleOf")(...a);
export const vector3ToStringOf: UnityBackend["vector3ToStringOf"] = (...a) =>
  member("vector3ToStringOf")(...a);
