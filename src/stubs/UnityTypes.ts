import { COLOR_NAMED_LANES } from "./ColorNamedValues.js";
import {
  mathfClamp,
  mathfClamp01,
  mathfClosestPowerOfTwo,
  mathfIsPowerOfTwo,
  mathfMax,
  mathfMin,
  mathfMoveTowards,
  mathfNextPowerOfTwo,
  mathfSign,
  mathfToInt,
} from "./MathfImpl.js";
import {
  mathfAcos,
  mathfAsin,
  mathfAtan,
  mathfAtan2,
  mathfCos,
  mathfExp,
  mathfLog,
  mathfLog10,
  mathfLogBase,
  mathfPowChecked,
  mathfSin,
  mathfTan,
} from "./MathImpl.js";
import { roundHalfEven } from "./RoundHalfEven.js";
import { runtimeTarget } from "./RuntimeTarget.js";
import type { TypeUdonBehaviour } from "./TypeUdonBehaviour.js";
import { UdonExtern, UdonStub } from "./UdonDecorators.js";
import type { UdonDouble, UdonFloat, UdonInt } from "./UdonTypes.js";
import type { MathfRuleName, UnityRandomGenerator } from "./UnityBackend.js";
import {
  angleOf,
  clampMagnitudeOf,
  colorGrayscaleOf,
  colorLerpUnclampedOf,
  createRandomGenerator,
  crossOf,
  distanceOf,
  dotOf,
  fromToRotationOf,
  gammaToLinearSpace,
  hsvToRgb,
  lerpOf,
  linearToGammaSpace,
  lookRotationOf,
  magnitudeOf,
  mathfRuleOf,
  moveTowardsOf,
  normalizedOf,
  perlinNoise,
  projectOf,
  projectOnPlaneOf,
  quaternionAngleOf,
  quaternionDotOf,
  quaternionEulerOf,
  quaternionLerpOf,
  quaternionNormalizeOf,
  reflectOf,
  rotateVectorOf,
  signedAngleOf,
  sqrMagnitudeOf,
  UnsupportedLocallyError,
  vector3ToStringOf,
} from "./UnityBackend.js";
import { UnmeasuredBehaviorError } from "./VrcJsonParser.js";

// Brands a number without rounding it: what the Node stubs compute must not change.
function float(value: number): UdonFloat {
  return value as UdonFloat;
}

/**
 * `never` and `any` satisfy every `extends` constraint, so a lookup written `GetComponent<never>()`
 * or `GetComponent<any>()` would be accepted although TypeUdon rejects both. The guard turns such a
 * call into one that needs an impossible argument.
 */
type NamedClass<_T> = [_T] extends [never]
  ? [never]
  : 0 extends 1 & _T
    ? [never]
    : [];

const single32 = Math.fround;
/** One float operation on two components, each read as the single it is stored as. */
const add32 = (a: number, b: number): number =>
  single32(single32(a) + single32(b));
const sub32 = (a: number, b: number): number =>
  single32(single32(a) - single32(b));
const mul32 = (a: number, b: number): number =>
  single32(single32(a) * single32(b));
const div32 = (a: number, b: number): number =>
  single32(single32(a) / single32(b));

export enum Space {
  World = 0,
  Self = 1,
}
export enum ForceMode {
  Force = 0,
  Impulse = 1,
  VelocityChange = 2,
  Acceleration = 5,
}
export enum AnimatorCullingMode {
  AlwaysAnimate = 0,
  CullUpdateTransforms = 1,
  CullCompletely = 2,
}
export enum AnimatorUpdateMode {
  Normal = 0,
  AnimatePhysics = 1,
  UnscaledTime = 2,
}
export enum AnimatorRecorderMode {
  Offline = 0,
  Playback = 1,
  Record = 2,
}
export enum AudioRolloffMode {
  Logarithmic = 0,
  Linear = 1,
  Custom = 2,
}
export enum FontStyle {
  Normal = 0,
  Bold = 1,
  Italic = 2,
  BoldAndItalic = 3,
}
export enum HorizontalWrapMode {
  Wrap = 0,
  Overflow = 1,
}
export enum ImageFillMethod {
  Horizontal = 0,
  Vertical = 1,
  Radial90 = 2,
  Radial180 = 3,
  Radial360 = 4,
}
export enum ImageType {
  Simple = 0,
  Sliced = 1,
  Tiled = 2,
  Filled = 3,
}
export enum InputFieldCharacterValidation {
  None = 0,
  Integer = 1,
  Decimal = 2,
  Alphanumeric = 3,
  Name = 4,
  EmailAddress = 5,
}
export enum InputFieldContentType {
  Standard = 0,
  Autocorrected = 1,
  IntegerNumber = 2,
  DecimalNumber = 3,
  Alphanumeric = 4,
  Name = 5,
  EmailAddress = 6,
  Password = 7,
  Pin = 8,
  Custom = 9,
}
export enum InputFieldInputType {
  Standard = 0,
  AutoCorrect = 1,
  Password = 2,
}
export enum InputFieldLineType {
  SingleLine = 0,
  MultiLineSubmit = 1,
  MultiLineNewline = 2,
}
export enum ScrollRectMovementType {
  Unrestricted = 0,
  Elastic = 1,
  Clamped = 2,
}
export enum ScrollRectScrollbarVisibility {
  Permanent = 0,
  AutoHide = 1,
  AutoHideAndExpandViewport = 2,
}
export enum ScrollbarDirection {
  LeftToRight = 0,
  RightToLeft = 1,
  BottomToTop = 2,
  TopToBottom = 3,
}
export enum SelectableTransition {
  None = 0,
  ColorTint = 1,
  SpriteSwap = 2,
  Animation = 3,
}
export enum SliderDirection {
  LeftToRight = 0,
  RightToLeft = 1,
  BottomToTop = 2,
  TopToBottom = 3,
}
export enum TextAnchor {
  UpperLeft = 0,
  UpperCenter = 1,
  UpperRight = 2,
  MiddleLeft = 3,
  MiddleCenter = 4,
  MiddleRight = 5,
  LowerLeft = 6,
  LowerCenter = 7,
  LowerRight = 8,
}
export enum VerticalWrapMode {
  Truncate = 0,
  Overflow = 1,
}
export enum AudioVelocityUpdateMode {
  Auto = 0,
  Fixed = 1,
  Dynamic = 2,
}
export enum CameraClearFlags {
  Skybox = 1,
  SolidColor = 2,
  Depth = 3,
  Nothing = 4,
}
export enum CameraGateFitMode {
  None = 0,
  Vertical = 1,
  Horizontal = 2,
  Fill = 3,
  Overscan = 4,
}
export enum CameraType {
  Game = 1,
  SceneView = 2,
  Preview = 4,
  VR = 8,
  Reflection = 16,
}
export enum CollisionDetectionMode {
  Discrete = 0,
  Continuous = 1,
  ContinuousDynamic = 2,
  ContinuousSpeculative = 3,
}
export enum DepthTextureMode {
  None = 0,
  Depth = 1,
  DepthNormals = 2,
  MotionVectors = 4,
}
export enum LightProbeUsage {
  Off = 0,
  BlendProbes = 1,
  UseProxyVolume = 2,
  CustomProvided = 4,
}
export enum LightRenderMode {
  Auto = 0,
  ForcePixel = 1,
  ForceVertex = 2,
}
export enum LightShadowCasterMode {
  Default = 0,
  NonLightmappedOnly = 1,
  Everything = 2,
}
export enum LightShadowResolution {
  Low = 0,
  Medium = 1,
  High = 2,
  VeryHigh = 3,
  FromQualitySettings = -1,
}
export enum LightShadows {
  None = 0,
  Hard = 1,
  Soft = 2,
}
export enum LightType {
  Spot = 0,
  Directional = 1,
  Point = 2,
  Area = 3,
  Rectangle = 3,
  Disc = 4,
}
export enum MotionVectorGenerationMode {
  Camera = 0,
  Object = 1,
  ForceNoMotion = 2,
}
export enum OpaqueSortMode {
  Default = 0,
  FrontToBack = 1,
  NoDistanceSort = 2,
}
export enum ReflectionProbeUsage {
  Off = 0,
  BlendProbes = 1,
  BlendProbesAndSkybox = 2,
  Simple = 3,
}
export enum RenderingPath {
  VertexLit = 0,
  Forward = 1,
  DeferredLighting = 2,
  DeferredShading = 3,
  UsePlayerSettings = -1,
}
export enum RigidbodyConstraints {
  None = 0,
  FreezePositionX = 2,
  FreezePositionY = 4,
  FreezePositionZ = 8,
  FreezePosition = 14,
  FreezeRotationX = 16,
  FreezeRotationY = 32,
  FreezeRotationZ = 64,
  FreezeRotation = 112,
  FreezeAll = 126,
}
export enum RigidbodyInterpolation {
  None = 0,
  Interpolate = 1,
  Extrapolate = 2,
}
export enum ShadowCastingMode {
  Off = 0,
  On = 1,
  TwoSided = 2,
  ShadowsOnly = 3,
}
export enum StereoTargetEyeMask {
  None = 0,
  Left = 1,
  Right = 2,
  Both = 3,
}
export enum TransparencySortMode {
  Default = 0,
  Perspective = 1,
  Orthographic = 2,
  CustomAxis = 3,
}
function hasInheritedAccessor(instance: object, property: string): boolean {
  for (
    let proto = Object.getPrototypeOf(instance) as object | null;
    proto !== null && proto !== UnityObject.prototype;
    proto = Object.getPrototypeOf(proto) as object | null
  ) {
    const descriptor = Object.getOwnPropertyDescriptor(proto, property);
    if (descriptor?.get !== undefined) return true;
  }
  return false;
}

@UdonStub("UnityEngine.Object")
export class UnityObject {
  // Declared so that only Unity object subclasses, not any object-shaped value, are assignable.
  // The member is never read: its presence is the brand, as in rust/assets/udon.d.ts.
  // `declare` emits nothing, so the brand does not change what Node enumerates on an instance.
  // biome-ignore lint/suspicious/noConfusingVoidType: `void` is the brand type, as in rust/assets/udon.d.ts.
  private declare readonly unityObjectBrand: void;

  declare name: string | null;

  constructor() {
    // Why not a field initializer: an own `name` would shadow the accessor `refuseProperties` installs on a subclass prototype.
    if (!hasInheritedAccessor(this, "name")) this.name = "";
  }

  static Destroy(_object: UnityObject): void;
  static Destroy(_object: UnityObject, _delay: UdonFloat): void;
  static Destroy(_object: UnityObject, _delay?: UdonFloat): void {}
}

@UdonStub("UnityEngine.Component")
export class Component extends UnityObject {
  get gameObject(): GameObject {
    return gameObjectOf(this);
  }

  get transform(): Transform {
    return this.gameObject.transform;
  }
}

/**
 * The hierarchy Unity keeps between GameObjects, their components and their transforms. A component meets its
 * GameObject on first use, so a stub made on its own behaves like one attached to a fresh, active object; the
 * private maps keep the model out of the members a program can see.
 */
const owners = new WeakMap<Component, GameObject>();
const transforms = new WeakMap<GameObject, Transform>();
const activeStates = new WeakMap<GameObject, boolean>();
const attached = new WeakMap<GameObject, Component[]>();
const parents = new WeakMap<Transform, Transform>();
const children = new WeakMap<Transform, Transform[]>();

function attach(owner: GameObject, component: Component): void {
  owners.set(component, owner);
  attached.set(owner, [...(attached.get(owner) ?? []), component]);
}

function gameObjectOf(component: Component): GameObject {
  let owner = owners.get(component);
  if (!owner) {
    owner = new GameObject();
    if (component instanceof Transform) {
      transforms.set(owner, component);
    }
    attach(owner, component);
  }
  return owner;
}

function transformOf(owner: GameObject): Transform {
  let transform = transforms.get(owner);
  if (!transform) {
    transform = new Transform();
    transforms.set(owner, transform);
    attach(owner, transform);
  }
  return transform;
}

// Walks of the parent chain below would not end on a cycle, so this runs before any of them.
function checkNoCycle(transform: Transform, parent: Transform | null): void {
  if (parent === transform || parent?.IsChildOf(transform)) {
    throw new Error("Cannot set the parent of a transform to its own child");
  }
}

/** Moves a transform under `parent` in the hierarchy; the callers place it. */
function reparent(transform: Transform, parent: Transform | null): void {
  checkNoCycle(transform, parent);
  const old = parents.get(transform);
  if (old) {
    children.set(
      old,
      (children.get(old) ?? []).filter((node) => node !== transform),
    );
  }
  if (parent) {
    parents.set(transform, parent);
    children.set(parent, [...(children.get(parent) ?? []), transform]);
  } else {
    parents.delete(transform);
  }
}

/**
 * Refuses what keeping the world pose of `transform` across a move under `parent` cannot model, so that a caller that
 * moves several transforms can find out before any of them moves.
 */
function checkWorldPoseAcross(
  transform: Transform,
  parent: Transform | null,
): void {
  if (transform instanceof RectTransform) {
    // Why refused: keeping a rect's world pose across a scaled parent is a property of Unity's layout that
    // these stubs have no model for.
    for (const across of [transform.parent, parent]) {
      const scale = across?.lossyScale;
      if (scale && (scale.x !== 1 || scale.y !== 1 || scale.z !== 1)) {
        throw new Error(
          "A rect transform keeping its world pose across a scaled parent is not modeled",
        );
      }
    }
  }
  void transform.position;
  scaleBelow(transform.lossyScale, parent);
}

/** The world scale that point and vector transforms multiply by. */
function finiteScale(transform: Transform): Vector3 {
  const scale = transform.lossyScale;
  if (![scale.x, scale.y, scale.z].every(Number.isFinite)) {
    throw new Error("A transform whose world scale overflows is not modeled");
  }
  return scale;
}

/** The world scale that the inverse point and vector transforms divide by. */
function invertibleScale(transform: Transform): Vector3 {
  for (let node: Transform | null = transform; node; node = node.parent) {
    const { x, y, z } = node.localScale;
    if ([x, y, z].some((n) => n === 0)) {
      throw new Error("A zero-scale transform's inverse is not modeled");
    }
  }
  const scale = finiteScale(transform);
  if (scale.x === 0 || scale.y === 0 || scale.z === 0) {
    throw new Error("A zero-scale transform's inverse is not modeled");
  }
  return scale;
}

/** The local scale that gives a transform below `parent` the world scale `scale`. */
function scaleBelow(scale: Vector3, parent: Transform | null): Vector3 {
  if (!parent) {
    return new Vector3(scale.x, scale.y, scale.z);
  }
  const above = parent.lossyScale;
  const divisible = (n: number) => Number.isFinite(n) && n !== 0;
  if (!divisible(above.x) || !divisible(above.y) || !divisible(above.z)) {
    throw new Error(
      "A zero-scale or non-finite-scale parent's children are not modeled",
    );
  }
  // Placing a world position under the parent inverts it, and that has to be refused before a move.
  invertibleScale(parent);
  const f = Math.fround;
  const below = new Vector3(
    float(f(scale.x / above.x)),
    float(f(scale.y / above.y)),
    float(f(scale.z / above.z)),
  );
  if (![below.x, below.y, below.z].every(Number.isFinite)) {
    throw new Error("A scale that is not finite is not modeled");
  }
  return below;
}

function markChanged(root: Transform): void {
  root.hasChanged = true;
  for (const child of children.get(root) ?? []) {
    markChanged(child);
  }
}

/** A member whose behaviour the public documentation does not define. */
export function undocumentedMember(member: string): Error {
  const error = new Error(`${member} is not implemented yet`);
  // The error name tells this refusal from an error a program throws itself.
  error.name = "UndocumentedMember";
  return error;
}

/**
 * Every read and write of these properties refuses, because no public documentation defines them.
 * Why not a plain field: a missing rule would read back `undefined` and a program would go on with it.
 */
export function refuseProperties(
  owner: { prototype: object; name: string },
  names: readonly string[],
): void {
  for (const name of names) {
    Object.defineProperty(owner.prototype, name, {
      configurable: true,
      enumerable: true,
      get(): never {
        throw undocumentedMember(`${owner.name}.${name} read`);
      },
      set(): never {
        throw undocumentedMember(`${owner.name}.${name} write`);
      },
    });
  }
}

/**
 * `Behaviour.isActiveAndEnabled`: enabled, on a GameObject that is active. A component that is
 * not attached to a GameObject counts as active.
 */
export function activeAndEnabled(component: {
  enabled?: boolean;
  gameObject?: { activeInHierarchy: boolean };
}): boolean {
  return (
    (component.enabled ?? true) &&
    (component.gameObject?.activeInHierarchy ?? true)
  );
}

@UdonStub("UnityEngine.GameObject")
export class GameObject extends UnityObject {
  // `name`: the GameObject constructor page (a new object is unnamed) and the Object.name page. `activeSelf`: the Unity
  // Manual page "GameObjects" (objects are active by default). `layer`: the Manual page "Layers" (layer 0 is Default).
  name: string | null = "";
  get activeSelf(): boolean {
    return activeStates.get(this) ?? true;
  }
  layer: UdonInt = 0n as UdonInt;
  get activeInHierarchy(): boolean {
    const parent = parents.get(this.transform);
    return this.activeSelf && (parent?.gameObject.activeInHierarchy ?? true);
  }
  declare isStatic: boolean; // refuses: no public page states its initial value
  get transform(): Transform {
    return transformOf(this);
  }

  static Find(_name: string): GameObject | null {
    return null;
  }

  SetActive(value: boolean): void {
    activeStates.set(this, value);
  }

  GetComponent(_type: typeof Transform): Transform | null;
  GetComponent(_type: typeof TextMeshPro): TextMeshPro | null;
  GetComponent(_type: typeof TextMeshProUGUI): TextMeshProUGUI | null;
  GetComponent(_type: typeof Renderer): Renderer | null;
  GetComponent<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): Transform | null;
  GetComponent<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshPro | null;
  GetComponent<_T extends TypeUdonBehaviour>(
    ..._guard: NamedClass<_T>
  ): _T | null;
  GetComponent<_T extends TextMeshProUGUI>(
    ..._guard: NamedClass<_T>
  ): TextMeshProUGUI | null;
  GetComponent(_type?: unknown): unknown {
    return null;
  }

  GetComponents(_type: typeof Transform): TransformArray;
  GetComponents(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponents<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponents<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponents(_type?: unknown, _includeInactive?: boolean): unknown {
    throw new Error("Unity runtime required for GetComponents");
  }

  GetComponentsInChildren(_type: typeof Transform): TransformArray;
  GetComponentsInChildren(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponentsInChildren(
    _type: typeof Transform,
    _includeInactive: boolean,
  ): TransformArray;
  GetComponentsInChildren(
    _type: typeof TextMeshPro,
    _includeInactive: boolean,
  ): TextMeshProArray;
  GetComponentsInChildren<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInChildren<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInChildren<_T extends Transform>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInChildren<_T extends TextMeshPro>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInChildren(
    _type?: unknown,
    _includeInactive?: boolean,
  ): unknown {
    throw new Error("Unity runtime required for GetComponentsInChildren");
  }

  GetComponentsInParent(_type: typeof Transform): TransformArray;
  GetComponentsInParent(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponentsInParent(
    _type: typeof Transform,
    _includeInactive: boolean,
  ): TransformArray;
  GetComponentsInParent(
    _type: typeof TextMeshPro,
    _includeInactive: boolean,
  ): TextMeshProArray;
  GetComponentsInParent<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInParent<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInParent<_T extends Transform>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInParent<_T extends TextMeshPro>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInParent(_type?: unknown, _includeInactive?: boolean): unknown {
    throw new Error("Unity runtime required for GetComponentsInParent");
  }
}

refuseProperties(GameObject, ["isStatic"]);

@UdonStub("UnityEngine.Transform")
export class Transform extends Component {
  // The local position is the one a plain transform keeps; its position is derived through the parent chain, so
  // moving a parent moves everything below it. A write flags the transform and everything below it as changed.
  #localPosition = new Vector3(float(0), float(0), float(0));
  #localScale = new Vector3(float(1), float(1), float(1));
  get rotation(): Quaternion {
    throw undocumentedMember("Transform.rotation read");
  }

  set rotation(_value: Quaternion) {
    throw undocumentedMember("Transform.rotation write");
  }

  get localRotation(): Quaternion {
    throw undocumentedMember("Transform.localRotation read");
  }

  set localRotation(_value: Quaternion) {
    throw undocumentedMember("Transform.localRotation write");
  }

  get eulerAngles(): Vector3 {
    throw undocumentedMember("Transform.eulerAngles read");
  }

  set eulerAngles(_value: Vector3) {
    throw undocumentedMember("Transform.eulerAngles write");
  }

  get localEulerAngles(): Vector3 {
    throw undocumentedMember("Transform.localEulerAngles read");
  }

  set localEulerAngles(_value: Vector3) {
    throw undocumentedMember("Transform.localEulerAngles write");
  }

  // True after instantiation, as https://docs.unity.com/en-us/engine/current/script-reference/unityengine/transform/haschanged states
  // (the position assignment on instantiation sets it).
  hasChanged: boolean = true;
  // The product of the local scales up the hierarchy, taken from the root down in binary32. The multiplication
  // order is not documented, so the last bit of a product of several scales is not claimed to match Unity.
  get lossyScale(): Vector3 {
    const chain: Transform[] = [];
    for (let node: Transform | null = this; node; node = node.parent) {
      chain.unshift(node);
    }
    let x = 1;
    let y = 1;
    let z = 1;
    for (const node of chain) {
      x = Math.fround(x * node.localScale.x);
      y = Math.fround(y * node.localScale.y);
      z = Math.fround(z * node.localScale.z);
    }
    return new Vector3(float(x), float(y), float(z));
  }
  get forward(): Vector3 {
    throw undocumentedMember("Transform.forward");
  }

  private set forward(_value: Vector3) {
    throw undocumentedMember("Transform.forward write");
  }

  get right(): Vector3 {
    throw undocumentedMember("Transform.right");
  }

  private set right(_value: Vector3) {
    throw undocumentedMember("Transform.right write");
  }

  get up(): Vector3 {
    throw undocumentedMember("Transform.up");
  }

  private set up(_value: Vector3) {
    throw undocumentedMember("Transform.up write");
  }
  get parent(): Transform | null {
    return parents.get(this) ?? null;
  }

  set parent(value: Transform | null) {
    this.SetParent(value, true);
  }

  get childCount(): UdonInt {
    return BigInt(children.get(this)?.length ?? 0) as UdonInt;
  }

  get position(): Vector3 {
    const local = this.localPosition;
    return this.parent ? this.parent.TransformPoint(local) : local;
  }

  set position(value: Vector3) {
    this.localPosition = this.parent
      ? this.parent.InverseTransformPoint(value)
      : new Vector3(value.x, value.y, value.z);
  }

  get localPosition(): Vector3 {
    const local = this.#localPosition;
    return new Vector3(local.x, local.y, local.z);
  }

  set localPosition(value: Vector3) {
    this.#localPosition = new Vector3(value.x, value.y, value.z);
    markChanged(this);
  }

  // A scale write moves what is below the transform too, so it flags the subtree like a position write.
  get localScale(): Vector3 {
    const scale = this.#localScale;
    return new Vector3(scale.x, scale.y, scale.z);
  }

  set localScale(value: Vector3) {
    this.#localScale = new Vector3(value.x, value.y, value.z);
    markChanged(this);
  }

  get transform(): Transform {
    return this;
  }

  name: string | null = "";
  declare readonly root: Transform;

  Find(_name: string): Transform | null {
    return null;
  }

  IsChildOf(parent: Transform): boolean {
    for (let node: Transform | null = this; node; node = node.parent) {
      if (node === parent) {
        return true;
      }
    }
    return false;
  }

  SetParent(parent: Transform | null): void;
  SetParent(parent: Transform | null, worldPositionStays: boolean): void;
  SetParent(parent: Transform | null, worldPositionStays = true): void {
    if (parent === this.parent) {
      return;
    }
    // The world pose is read, and the new parent checked, before the hierarchy changes: a refused parent leaves
    // the transform where it was.
    checkNoCycle(this, parent);
    if (worldPositionStays) {
      checkWorldPoseAcross(this, parent);
    }
    const stays = worldPositionStays
      ? {
          world: this.position,
          scale: this.lossyScale,
        }
      : null;
    const localScale = stays ? scaleBelow(stays.scale, parent) : null;
    reparent(this, parent);
    if (stays && localScale) {
      this.localScale = localScale;
      this.position = stays.world;
    }
    markChanged(this);
  }

  // The children become scene roots that keep their world pose: the position and the scale they had in the world.
  DetachChildren(): void {
    const detached = [...(children.get(this) ?? [])];
    for (const child of detached) {
      checkWorldPoseAcross(child, null); // before any child moves
    }
    for (const child of detached) {
      child.SetParent(null, true);
    }
  }

  // Moves the transform, and with it everything below it, by `delta` in world space: its local position moves by the
  // delta over the parent's scale.
  Translate(translation: Vector3): void;
  Translate(translation: Vector3, relativeTo: Space): void;
  Translate(x: UdonFloat, y: UdonFloat, z: UdonFloat): void;
  Translate(
    xOrTranslation: Vector3 | UdonFloat,
    yOrSpace?: UdonFloat | Space,
    z?: UdonFloat,
  ): void {
    const delta =
      typeof xOrTranslation === "number"
        ? new Vector3(xOrTranslation, yOrSpace as UdonFloat, z as UdonFloat)
        : xOrTranslation;
    void this.lossyScale; // a rotated transform is refused, as for the parent below
    const above = this.parent
      ? invertibleScale(this.parent)
      : new Vector3(float(1), float(1), float(1));
    const f = Math.fround;
    const local = this.localPosition;
    this.localPosition = new Vector3(
      float(f(local.x + f(delta.x / above.x))),
      float(f(local.y + f(delta.y / above.y))),
      float(f(local.z + f(delta.z / above.z))),
    );
  }

  // The rotating members are refused: this stub keeps no rotation.
  Rotate(axis: Vector3, angle: UdonFloat): void;
  Rotate(axis: Vector3, angle: UdonFloat, relativeTo: Space): void;
  Rotate(eulers: Vector3): void;
  Rotate(eulers: Vector3, relativeTo: Space): void;
  Rotate(xAngle: UdonFloat, yAngle: UdonFloat, zAngle: UdonFloat): void;
  Rotate(
    xAngle: UdonFloat,
    yAngle: UdonFloat,
    zAngle: UdonFloat,
    relativeTo: Space,
  ): void;
  Rotate(...args: unknown[]): void {
    void args;
    throw undocumentedMember("Transform.Rotate");
  }

  RotateAround(_point: Vector3, _axis: Vector3, _angle: UdonFloat): never {
    throw undocumentedMember("Transform.RotateAround");
  }

  LookAt(target: Transform | null): void;
  LookAt(target: Transform | null, worldUp: Vector3): void;
  LookAt(worldPosition: Vector3): void;
  LookAt(worldPosition: Vector3, worldUp: Vector3): void;
  LookAt(_target: Transform | Vector3 | null, _worldUp?: Vector3): void {
    throw undocumentedMember("Transform.LookAt");
  }

  TransformPoint(point: Vector3): Vector3 {
    const scale = finiteScale(this);
    const at = this.position;
    const f = Math.fround;
    return new Vector3(
      float(f(at.x + f(scale.x * point.x))),
      float(f(at.y + f(scale.y * point.y))),
      float(f(at.z + f(scale.z * point.z))),
    );
  }

  InverseTransformPoint(point: Vector3): Vector3 {
    const scale = invertibleScale(this);
    const at = this.position;
    const f = Math.fround;
    return new Vector3(
      float(f(f(point.x - at.x) / scale.x)),
      float(f(f(point.y - at.y) / scale.y)),
      float(f(f(point.z - at.z) / scale.z)),
    );
  }

  TransformDirection(_direction: Vector3): Vector3 {
    throw undocumentedMember("Transform.TransformDirection");
  }

  InverseTransformDirection(_direction: Vector3): Vector3 {
    throw undocumentedMember("Transform.InverseTransformDirection");
  }

  TransformVector(vector: Vector3): Vector3 {
    const scale = finiteScale(this);
    const f = Math.fround;
    return new Vector3(
      float(f(scale.x * vector.x)),
      float(f(scale.y * vector.y)),
      float(f(scale.z * vector.z)),
    );
  }

  InverseTransformVector(vector: Vector3): Vector3 {
    const scale = invertibleScale(this);
    const f = Math.fround;
    return new Vector3(
      float(f(vector.x / scale.x)),
      float(f(vector.y / scale.y)),
      float(f(vector.z / scale.z)),
    );
  }

  GetChild(index: UdonInt): Transform {
    const child = children.get(this)?.[Number(index)];
    if (!child) {
      throw new Error(`Transform child out of bounds: ${index}`);
    }
    return child;
  }

  // A root has no siblings the stubs know of, so it is always the first.
  GetSiblingIndex(): UdonInt {
    const siblings = children.get(this.parent as Transform) ?? [this];
    return BigInt(siblings.indexOf(this)) as UdonInt;
  }

  // The public documentation does not define an index outside the siblings, so it is refused.
  SetSiblingIndex(index: UdonInt): void {
    const siblings = children.get(this.parent as Transform);
    if (!siblings) {
      return;
    }
    const at = Number(index);
    if (at < 0 || at >= siblings.length) {
      throw undocumentedMember(
        "Transform.SetSiblingIndex outside the siblings",
      );
    }
    siblings.splice(siblings.indexOf(this), 1);
    siblings.splice(at, 0, this);
  }

  SetAsFirstSibling(): void {
    this.SetSiblingIndex(0n as UdonInt);
  }

  SetAsLastSibling(): void {
    const siblings = children.get(this.parent as Transform);
    this.SetSiblingIndex(BigInt((siblings?.length ?? 1) - 1) as UdonInt);
  }

  GetComponent(_type: typeof Transform): Transform | null;
  GetComponent(_type: typeof TextMeshPro): TextMeshPro | null;
  GetComponent(_type: typeof TextMeshProUGUI): TextMeshProUGUI | null;
  GetComponent<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): Transform | null;
  GetComponent<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshPro | null;
  GetComponent<_T extends TextMeshProUGUI>(
    ..._guard: NamedClass<_T>
  ): TextMeshProUGUI | null;
  GetComponent(_type?: unknown): unknown {
    return null;
  }

  GetComponents(_type: typeof Transform): TransformArray;
  GetComponents(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponents<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponents<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponents(_type?: unknown, _includeInactive?: boolean): unknown {
    throw new Error("Unity runtime required for GetComponents");
  }

  GetComponentsInChildren(_type: typeof Transform): TransformArray;
  GetComponentsInChildren(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponentsInChildren(
    _type: typeof Transform,
    _includeInactive: boolean,
  ): TransformArray;
  GetComponentsInChildren(
    _type: typeof TextMeshPro,
    _includeInactive: boolean,
  ): TextMeshProArray;
  GetComponentsInChildren<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInChildren<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInChildren<_T extends Transform>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInChildren<_T extends TextMeshPro>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInChildren(
    _type?: unknown,
    _includeInactive?: boolean,
  ): unknown {
    throw new Error("Unity runtime required for GetComponentsInChildren");
  }

  GetComponentsInParent(_type: typeof Transform): TransformArray;
  GetComponentsInParent(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponentsInParent(
    _type: typeof Transform,
    _includeInactive: boolean,
  ): TransformArray;
  GetComponentsInParent(
    _type: typeof TextMeshPro,
    _includeInactive: boolean,
  ): TextMeshProArray;
  GetComponentsInParent<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInParent<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInParent<_T extends Transform>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInParent<_T extends TextMeshPro>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInParent(_type?: unknown, _includeInactive?: boolean): unknown {
    throw new Error("Unity runtime required for GetComponentsInParent");
  }
}

@UdonStub("UnityEngine.Component[]")
export class TransformArray {
  readonly Length: UdonInt = 0n as UdonInt;

  Get(_index: UdonInt): Transform {
    throw new Error("Unity runtime required for TransformArray.Get");
  }
}

@UdonStub("UnityEngine.Material[]")
export class MaterialArray {
  readonly Length: UdonInt = 0n as UdonInt;

  Get(_index: UdonInt): Material | null {
    throw new Error("Unity runtime required for MaterialArray.Get");
  }
}

@UdonStub("UnityEngine.Component[]")
export class TextMeshProArray {
  readonly Length: UdonInt = 0n as UdonInt;

  Get(_index: UdonInt): TextMeshPro {
    throw new Error("Unity runtime required for TextMeshProArray.Get");
  }
}

@UdonStub("UnityEngine.Vector3")
export class Vector3 {
  x: UdonFloat;
  y: UdonFloat;
  z: UdonFloat;

  toString(): string {
    return vector3ToStringOf([this.x, this.y, this.z]);
  }

  get magnitude(): UdonFloat {
    return magnitudeOf([this.x, this.y, this.z]) as UdonFloat;
  }

  get sqrMagnitude(): UdonFloat {
    return sqrMagnitudeOf([this.x, this.y, this.z]) as UdonFloat;
  }

  // An instance normalized field recursively constructed another Vector3 during
  // initialization and could overflow the Node stack on import. A getter avoids
  // eager self-construction.

  get normalized(): Vector3 {
    const [x = 0, y = 0, z = 0] = normalizedOf([this.x, this.y, this.z]);
    return new Vector3(float(x), float(y), float(z));
  }

  constructor(x: UdonFloat, y: UdonFloat, z: UdonFloat) {
    this.x = Math.fround(x) as UdonFloat;
    this.y = Math.fround(y) as UdonFloat;
    this.z = Math.fround(z) as UdonFloat;
  }

  /** .NET operator + as a method, one Vector3 extern. */
  Add(other: Vector3): Vector3 {
    return new Vector3(
      float(add32(this.x, other.x)),
      float(add32(this.y, other.y)),
      float(add32(this.z, other.z)),
    );
  }

  /** .NET operator - as a method, one Vector3 extern. */
  Subtract(other: Vector3): Vector3 {
    return new Vector3(
      float(sub32(this.x, other.x)),
      float(sub32(this.y, other.y)),
      float(sub32(this.z, other.z)),
    );
  }

  /** .NET operator * (Vector3, float) as a method, one Vector3 extern. */
  Multiply(scalar: UdonFloat): Vector3 {
    return new Vector3(
      float(mul32(this.x, scalar)),
      float(mul32(this.y, scalar)),
      float(mul32(this.z, scalar)),
    );
  }

  /** Vector3.Dot as a method, one Vector3 extern. */
  Dot(other: Vector3): UdonFloat {
    return dotOf([this.x, this.y, this.z], [other.x, other.y, other.z], () =>
      undocumentedMember("Vector3.Dot"),
    ) as UdonFloat;
  }

  /** Vector3.Scale as a method (component-wise product), one Vector3 extern. */
  Scale(other: Vector3): Vector3 {
    return new Vector3(
      float(mul32(this.x, other.x)),
      float(mul32(this.y, other.y)),
      float(mul32(this.z, other.z)),
    );
  }

  /** The Vector3 / float operator as a method, one Vector3 extern. */
  Lerp(other: Vector3, t: UdonFloat): Vector3 {
    const [x = 0, y = 0, z = 0] = lerpOf(
      [this.x, this.y, this.z],
      [other.x, other.y, other.z],
      t,
      true,
    );
    return new Vector3(float(x), float(y), float(z));
  }

  Divide(scalar: UdonFloat): Vector3 {
    return new Vector3(
      float(div32(this.x, scalar)),
      float(div32(this.y, scalar)),
      float(div32(this.z, scalar)),
    );
  }

  /** Vector3.Cross as a method, one Vector3 extern. */
  Cross(other: Vector3): Vector3 {
    const [x = 0, y = 0, z = 0] = crossOf(
      [this.x, this.y, this.z],
      [other.x, other.y, other.z],
    );
    return new Vector3(float(x), float(y), float(z));
  }

  /** Vector3.Distance as a method, one Vector3 extern. */
  Distance(other: Vector3): UdonFloat {
    return distanceOf(
      [this.x, this.y, this.z],
      [other.x, other.y, other.z],
    ) as UdonFloat;
  }

  static readonly zero: Vector3 = new Vector3(float(0), float(0), float(0));
  static readonly one: Vector3 = new Vector3(float(1), float(1), float(1));
  static readonly up: Vector3 = new Vector3(float(0), float(1), float(0));
  static readonly forward: Vector3 = new Vector3(float(0), float(0), float(1));
  static readonly back: Vector3 = new Vector3(float(0), float(0), float(-1));
  static readonly down: Vector3 = new Vector3(float(0), float(-1), float(0));
  static readonly left: Vector3 = new Vector3(float(-1), float(0), float(0));
  static readonly right: Vector3 = new Vector3(float(1), float(0), float(0));
  static readonly positiveInfinity: Vector3 = new Vector3(
    float(Number.POSITIVE_INFINITY),
    float(Number.POSITIVE_INFINITY),
    float(Number.POSITIVE_INFINITY),
  );
  static readonly negativeInfinity: Vector3 = new Vector3(
    float(Number.NEGATIVE_INFINITY),
    float(Number.NEGATIVE_INFINITY),
    float(Number.NEGATIVE_INFINITY),
  );

  static Distance(a: Vector3, b: Vector3): UdonFloat {
    return distanceOf([a.x, a.y, a.z], [b.x, b.y, b.z]) as UdonFloat;
  }

  // biome-ignore lint/suspicious/useAdjacentOverloadSignatures: static and instance members are different members of the class.
  static Lerp(a: Vector3, b: Vector3, t: UdonFloat): Vector3 {
    const [x = 0, y = 0, z = 0] = lerpOf(
      [a.x, a.y, a.z],
      [b.x, b.y, b.z],
      t,
      true,
    );
    return new Vector3(float(x), float(y), float(z));
  }

  static Scale(a: Vector3, b: Vector3): Vector3 {
    return new Vector3(
      float(mul32(a.x, b.x)),
      float(mul32(a.y, b.y)),
      float(mul32(a.z, b.z)),
    );
  }

  static Cross(a: Vector3, b: Vector3): Vector3 {
    const [x = 0, y = 0, z = 0] = crossOf([a.x, a.y, a.z], [b.x, b.y, b.z]);
    return new Vector3(float(x), float(y), float(z));
  }

  static Dot(a: Vector3, b: Vector3): UdonFloat {
    return dotOf([a.x, a.y, a.z], [b.x, b.y, b.z], () =>
      undocumentedMember("Vector3.Dot"),
    ) as UdonFloat;
  }

  static Angle(a: Vector3, b: Vector3): UdonFloat {
    return angleOf([a.x, a.y, a.z], [b.x, b.y, b.z]) as UdonFloat;
  }

  static ClampMagnitude(v: Vector3, maxLength: UdonFloat): Vector3 {
    const [x = 0, y = 0, z = 0] = clampMagnitudeOf([v.x, v.y, v.z], maxLength);
    return new Vector3(float(x), float(y), float(z));
  }

  static LerpUnclamped(a: Vector3, b: Vector3, t: UdonFloat): Vector3 {
    const [x = 0, y = 0, z = 0] = lerpOf(
      [a.x, a.y, a.z],
      [b.x, b.y, b.z],
      t,
      false,
    );
    return new Vector3(float(x), float(y), float(z));
  }

  static Max(a: Vector3, b: Vector3): Vector3 {
    return new Vector3(
      a.x > b.x ? a.x : b.x,
      a.y > b.y ? a.y : b.y,
      a.z > b.z ? a.z : b.z,
    );
  }

  static Min(a: Vector3, b: Vector3): Vector3 {
    return new Vector3(
      a.x < b.x ? a.x : b.x,
      a.y < b.y ? a.y : b.y,
      a.z < b.z ? a.z : b.z,
    );
  }

  static MoveTowards(
    current: Vector3,
    target: Vector3,
    maxDistanceDelta: UdonFloat,
  ): Vector3 {
    const [x = 0, y = 0, z = 0] = moveTowardsOf(
      [current.x, current.y, current.z],
      [target.x, target.y, target.z],
      maxDistanceDelta,
    );
    return new Vector3(float(x), float(y), float(z));
  }

  static Project(v: Vector3, onNormal: Vector3): Vector3 {
    const [x = 0, y = 0, z = 0] = projectOf(
      [v.x, v.y, v.z],
      [onNormal.x, onNormal.y, onNormal.z],
    );
    return new Vector3(float(x), float(y), float(z));
  }

  static ProjectOnPlane(v: Vector3, planeNormal: Vector3): Vector3 {
    const [x = 0, y = 0, z = 0] = projectOnPlaneOf(
      [v.x, v.y, v.z],
      [planeNormal.x, planeNormal.y, planeNormal.z],
    );
    return new Vector3(float(x), float(y), float(z));
  }

  static Reflect(inDirection: Vector3, inNormal: Vector3): Vector3 {
    const [x = 0, y = 0, z = 0] = reflectOf(
      [inDirection.x, inDirection.y, inDirection.z],
      [inNormal.x, inNormal.y, inNormal.z],
      () => undocumentedMember("Vector3.Reflect"),
    );
    return new Vector3(float(x), float(y), float(z));
  }

  static SignedAngle(from: Vector3, to: Vector3, axis: Vector3): UdonFloat {
    return signedAngleOf(
      [from.x, from.y, from.z],
      [to.x, to.y, to.z],
      [axis.x, axis.y, axis.z],
    ) as UdonFloat;
  }
}

// The public documentation does not define the defaults and the vector rules of a material and a property block, so
// every member refuses.
@UdonStub("UnityEngine.MaterialPropertyBlock")
export class MaterialPropertyBlock {
  declare readonly isEmpty: boolean;

  Clear(): void {
    throw undocumentedMember("MaterialPropertyBlock.Clear");
  }

  SetFloat(_key: string, _value: UdonFloat): void {
    throw undocumentedMember("MaterialPropertyBlock.SetFloat");
  }

  SetInt(_key: string, _value: UdonInt): void {
    throw undocumentedMember("MaterialPropertyBlock.SetInt");
  }

  SetInteger(_key: string, _value: UdonInt): void {
    throw undocumentedMember("MaterialPropertyBlock.SetInteger");
  }

  SetColor(_key: string, _value: Color): void {
    throw undocumentedMember("MaterialPropertyBlock.SetColor");
  }

  SetVector(_key: string, _value: Vector4): void {
    throw undocumentedMember("MaterialPropertyBlock.SetVector");
  }

  GetFloat(_key: string): UdonFloat {
    throw undocumentedMember("MaterialPropertyBlock.GetFloat");
  }

  GetInt(_key: string): UdonInt {
    throw undocumentedMember("MaterialPropertyBlock.GetInt");
  }

  GetInteger(_key: string): UdonInt {
    throw undocumentedMember("MaterialPropertyBlock.GetInteger");
  }

  GetColor(_key: string): Color {
    throw undocumentedMember("MaterialPropertyBlock.GetColor");
  }

  GetVector(_key: string): Vector4 {
    throw undocumentedMember("MaterialPropertyBlock.GetVector");
  }

  HasFloat(_key: string): boolean {
    throw undocumentedMember("MaterialPropertyBlock.HasFloat");
  }

  HasInt(_key: string): boolean {
    throw undocumentedMember("MaterialPropertyBlock.HasInt");
  }

  HasInteger(_key: string): boolean {
    throw undocumentedMember("MaterialPropertyBlock.HasInteger");
  }

  HasVector(_key: string): boolean {
    throw undocumentedMember("MaterialPropertyBlock.HasVector");
  }

  HasColor(_key: string): boolean {
    throw undocumentedMember("MaterialPropertyBlock.HasColor");
  }

  HasProperty(_key: string): boolean {
    throw undocumentedMember("MaterialPropertyBlock.HasProperty");
  }
}

refuseProperties(MaterialPropertyBlock, ["isEmpty"]);

@UdonStub("UnityEngine.Material")
export class Material extends UnityObject {
  declare color: Color;
  declare mainTextureOffset: Vector2;
  declare mainTextureScale: Vector2;
  declare name: string | null;
  declare renderQueue: UdonInt;
  declare enableInstancing: boolean;
  declare doubleSidedGI: boolean;

  SetColor(_name: string, _value: Color): void {
    throw undocumentedMember("Material.SetColor");
  }

  GetColor(_name: string): Color {
    throw undocumentedMember("Material.GetColor");
  }

  SetTextureOffset(_name: string, _value: Vector2): void {
    throw undocumentedMember("Material.SetTextureOffset");
  }

  SetTextureScale(_name: string, _value: Vector2): void {
    throw undocumentedMember("Material.SetTextureScale");
  }

  SetFloat(_name: string, _value: UdonFloat): void {
    throw undocumentedMember("Material.SetFloat");
  }
}

refuseProperties(Material, [
  "color",
  "mainTextureOffset",
  "mainTextureScale",
  "name",
  "renderQueue",
  "enableInstancing",
  "doubleSidedGI",
]);

@UdonStub("UnityEngine.Renderer")
// Initial values kept: lightProbeUsage (Blend Probes) and allowOcclusionWhenDynamic (Dynamic Occlusion), which the Manual page
// https://docs.unity3d.com/Manual/class-MeshRenderer.html states as defaults. `enabled` and `name` answer true and "" with no page
// behind them. shadowCastingMode (On) and receiveShadows (true): "Both are enabled by default" on the page
// https://docs.unity.com/en-us/engine/current/manual/lighting-overview/shadows/shadow-performance (Troubleshooting shadows).
// Every other property of the class refuses, because no public page states its initial value.
export class Renderer extends Component {
  lightProbeUsage: LightProbeUsage = LightProbeUsage.BlendProbes;
  declare motionVectorGenerationMode: MotionVectorGenerationMode;
  declare reflectionProbeUsage: ReflectionProbeUsage;
  shadowCastingMode: ShadowCastingMode = ShadowCastingMode.On;
  enabled: boolean = true;
  name: string | null = "";
  allowOcclusionWhenDynamic: boolean = true;
  declare forceRenderingOff: boolean;
  receiveShadows: boolean = true;
  declare sortingOrder: UdonInt;
  declare rendererPriority: UdonInt;
  declare staticShadowCaster: boolean;
  declare readonly materials: MaterialArray;
  declare material: Material | null;

  SetPropertyBlock(_properties: MaterialPropertyBlock | null): void {
    throw undocumentedMember("Renderer.SetPropertyBlock");
  }

  GetPropertyBlock(_properties: MaterialPropertyBlock): void {
    throw undocumentedMember("Renderer.GetPropertyBlock");
  }

  HasPropertyBlock(): boolean {
    throw undocumentedMember("Renderer.HasPropertyBlock");
  }
}

refuseProperties(Renderer, ["material", "materials"]);
refuseProperties(Renderer, [
  "sortingOrder",
  "motionVectorGenerationMode",
  "reflectionProbeUsage",
  "forceRenderingOff",
  "rendererPriority",
  "staticShadowCaster",
]);

@UdonStub("TMPro.TextMeshProUGUI")
export class TextMeshProUGUI extends Component {
  enabled: boolean = true;
  text: string | null = "";
  declare color: Color;

  GetComponent(_type: typeof Transform): Transform | null;
  GetComponent(_type: typeof TextMeshPro): TextMeshPro | null;
  GetComponent(_type: typeof TextMeshProUGUI): TextMeshProUGUI | null;
  GetComponent<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): Transform | null;
  GetComponent<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshPro | null;
  GetComponent<_T extends TextMeshProUGUI>(
    ..._guard: NamedClass<_T>
  ): TextMeshProUGUI | null;
  GetComponent(_type?: unknown): unknown {
    return null;
  }
}

refuseProperties(TextMeshProUGUI, ["color"]);

@UdonStub("TMPro.TextMeshPro")
export class TextMeshPro extends Component {
  enabled: boolean = true;
  text: string | null = "";
  declare color: Color;

  GetComponent(_type: typeof Transform): Transform | null;
  GetComponent(_type: typeof TextMeshPro): TextMeshPro | null;
  GetComponent(_type: typeof TextMeshProUGUI): TextMeshProUGUI | null;
  GetComponent<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): Transform | null;
  GetComponent<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshPro | null;
  GetComponent<_T extends TextMeshProUGUI>(
    ..._guard: NamedClass<_T>
  ): TextMeshProUGUI | null;
  GetComponent(_type?: unknown): unknown {
    return null;
  }

  GetComponents(_type: typeof Transform): TransformArray;
  GetComponents(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponents<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponents<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponents(_type?: unknown, _includeInactive?: boolean): unknown {
    throw new Error("Unity runtime required for GetComponents");
  }

  GetComponentsInChildren(_type: typeof Transform): TransformArray;
  GetComponentsInChildren(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponentsInChildren(
    _type: typeof Transform,
    _includeInactive: boolean,
  ): TransformArray;
  GetComponentsInChildren(
    _type: typeof TextMeshPro,
    _includeInactive: boolean,
  ): TextMeshProArray;
  GetComponentsInChildren<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInChildren<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInChildren<_T extends Transform>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInChildren<_T extends TextMeshPro>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInChildren(
    _type?: unknown,
    _includeInactive?: boolean,
  ): unknown {
    throw new Error("Unity runtime required for GetComponentsInChildren");
  }

  GetComponentsInParent(_type: typeof Transform): TransformArray;
  GetComponentsInParent(_type: typeof TextMeshPro): TextMeshProArray;
  GetComponentsInParent(
    _type: typeof Transform,
    _includeInactive: boolean,
  ): TransformArray;
  GetComponentsInParent(
    _type: typeof TextMeshPro,
    _includeInactive: boolean,
  ): TextMeshProArray;
  GetComponentsInParent<_T extends Transform>(
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInParent<_T extends TextMeshPro>(
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInParent<_T extends Transform>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TransformArray;
  GetComponentsInParent<_T extends TextMeshPro>(
    _includeInactive: boolean,
    ..._guard: NamedClass<_T>
  ): TextMeshProArray;
  GetComponentsInParent(_type?: unknown, _includeInactive?: boolean): unknown {
    throw new Error("Unity runtime required for GetComponentsInParent");
  }
}

refuseProperties(TextMeshPro, ["color"]);

let randomGenerator: UnityRandomGenerator | undefined;
const randomState = (): UnityRandomGenerator => {
  if (randomGenerator === undefined) {
    throw new UnsupportedLocallyError(
      "Random used before InitState: the unseeded sequence is not documented",
    );
  }
  if (randomGenerator.isUndetermined) {
    throw new UnsupportedLocallyError(
      "Random state is unknown after an empty int range; call InitState",
    );
  }
  return randomGenerator;
};

@UdonStub("UnityEngine.Random")
export class Random {
  static InitState(seed: UdonInt): void {
    randomGenerator = createRandomGenerator(Number(BigInt.asIntN(32, seed)));
  }
  static get value(): UdonFloat {
    return randomState().value() as UdonFloat;
  }
  static Range(_minInclusive: UdonInt, _maxExclusive: UdonInt): UdonInt;
  static Range(_minInclusive: UdonFloat, _maxInclusive: UdonFloat): UdonFloat;
  static Range(
    min: UdonFloat | UdonInt,
    max: UdonFloat | UdonInt,
  ): UdonFloat | UdonInt {
    const state = randomState();
    if (typeof min === "bigint" && typeof max === "bigint") {
      return BigInt(state.rangeInt(Number(min), Number(max))) as UdonInt;
    }
    return state.rangeFloat(Number(min), Number(max)) as UdonFloat;
  }
  static get insideUnitCircle(): Vector2 {
    const [x, y] = randomState().insideUnitCircle();
    return new Vector2(float(x), float(y));
  }
  static get insideUnitSphere(): Vector3 {
    const [x, y, z] = randomState().insideUnitSphere();
    return new Vector3(float(x), float(y), float(z));
  }
  static get onUnitSphere(): Vector3 {
    const [x, y, z] = randomState().onUnitSphere();
    return new Vector3(float(x), float(y), float(z));
  }
  static get rotation(): Quaternion {
    const [x, y, z, w] = randomState().rotation();
    return new Quaternion(float(x), float(y), float(z), float(w));
  }
  static get rotationUniform(): Quaternion {
    const [x, y, z, w] = randomState().rotationUniform();
    return new Quaternion(float(x), float(y), float(z), float(w));
  }
}

@UdonStub("UnityEngine.Time")
export class Time {
  static readonly deltaTime: UdonFloat;
  static readonly fixedTime: UdonFloat;
  static readonly fixedUnscaledDeltaTime: UdonFloat;
  static readonly fixedUnscaledTime: UdonFloat;
  static readonly realtimeSinceStartup: UdonFloat;
  static readonly smoothDeltaTime: UdonFloat;
  static readonly time: UdonFloat;
  static readonly timeSinceLevelLoad: UdonFloat;
  static readonly unscaledDeltaTime: UdonFloat;
  static readonly unscaledTime: UdonFloat;
  static fixedDeltaTime: UdonFloat;
  static readonly fixedTimeAsDouble: UdonDouble;
  static readonly fixedUnscaledTimeAsDouble: UdonDouble;
  static readonly realtimeSinceStartupAsDouble: UdonDouble;
  static readonly timeAsDouble: UdonDouble;
  static readonly timeSinceLevelLoadAsDouble: UdonDouble;
  static readonly unscaledTimeAsDouble: UdonDouble;
  static readonly frameCount: UdonInt;
  static readonly inFixedTimeStep: boolean;
}

/** `Mathf.Pow`: the power taken in binary64 and rounded to binary32; the documentation does not say what precision Unity uses. */
function mathfPow(x: number, y: number): number {
  return mathfPowChecked(x, y);
}

function clampInt(value: bigint, low: bigint, high: bigint): bigint {
  return value < low ? low : value > high ? high : value;
}

/** A `Mathf` member of binary32 arguments, answered by the registered backend or else by the textbook formula. */
function mathfRule(name: MathfRuleName, ...args: UdonFloat[]): UdonFloat {
  return mathfRuleOf(
    name,
    runtimeTarget(),
    args.map((a) => Math.fround(a)),
  ) as UdonFloat;
}

@UdonStub("UnityEngine.Mathf")
export class Mathf {
  static readonly PI: UdonFloat = Math.fround(Math.PI) as UdonFloat;
  static readonly Deg2Rad: UdonFloat = Math.fround(
    (Math.PI * 2) / 360,
  ) as UdonFloat;
  static readonly Rad2Deg: UdonFloat = Math.fround(
    360 / (Math.PI * 2),
  ) as UdonFloat;
  static readonly Epsilon: UdonFloat = (2 ** -149) as UdonFloat;
  static readonly Infinity: UdonFloat = Number.POSITIVE_INFINITY as UdonFloat;
  static readonly NegativeInfinity: UdonFloat =
    Number.NEGATIVE_INFINITY as UdonFloat;
  static Abs(value: UdonFloat): UdonFloat;
  static Abs(value: UdonInt): UdonInt;
  static Abs(value: UdonFloat | UdonInt): UdonFloat | UdonInt {
    if (typeof value === "bigint") {
      // The stub's overflow contract is not a guarantee about all Unity runtimes.
      if (value === -2147483648n) {
        throw new Error(
          "System.OverflowException: Mathf.Abs overflows for the minimum Int32 value",
        );
      }
      return (value < 0n ? -value : value) as UdonInt;
    }
    return Math.abs(value) as UdonFloat;
  }
  static Ceil(value: UdonFloat): UdonFloat {
    return Math.ceil(Math.fround(value)) as UdonFloat;
  }
  static CeilToInt(value: UdonFloat): UdonInt {
    return BigInt(mathfToInt(Math.ceil(Math.fround(value)))) as UdonInt;
  }
  static Clamp(value: UdonFloat, min: UdonFloat, max: UdonFloat): UdonFloat;
  static Clamp(value: UdonInt, min: UdonInt, max: UdonInt): UdonInt;
  static Clamp<T extends UdonFloat | UdonInt>(value: T, min: T, max: T): T {
    if (typeof value === "bigint") {
      return clampInt(value, min as bigint, max as bigint) as T;
    }
    return mathfClamp(
      Math.fround(value),
      Math.fround(min as number),
      Math.fround(max as number),
    ) as T;
  }
  static Clamp01(value: UdonFloat): UdonFloat {
    return mathfClamp01(Math.fround(value)) as UdonFloat;
  }
  static Floor(value: UdonFloat): UdonFloat {
    return Math.floor(Math.fround(value)) as UdonFloat;
  }
  static FloorToInt(value: UdonFloat): UdonInt {
    return BigInt(mathfToInt(Math.floor(Math.fround(value)))) as UdonInt;
  }
  static Lerp(a: UdonFloat, b: UdonFloat, t: UdonFloat): UdonFloat {
    return mathfRule("lerp", a, b, t);
  }
  static Max(a: UdonFloat, b: UdonFloat): UdonFloat;
  static Max(a: UdonInt, b: UdonInt): UdonInt;
  static Max<T extends UdonFloat | UdonInt>(a: T, b: T): T {
    return (
      typeof a === "bigint"
        ? a > (b as bigint)
          ? a
          : b
        : mathfMax(Math.fround(a), Math.fround(b as number))
    ) as T;
  }
  static Min(a: UdonFloat, b: UdonFloat): UdonFloat;
  static Min(a: UdonInt, b: UdonInt): UdonInt;
  static Min<T extends UdonFloat | UdonInt>(a: T, b: T): T {
    return (
      typeof a === "bigint"
        ? a < (b as bigint)
          ? a
          : b
        : mathfMin(Math.fround(a), Math.fround(b as number))
    ) as T;
  }
  static Pow(a: UdonFloat, b: UdonFloat): UdonFloat {
    return mathfPow(Math.fround(a), Math.fround(b)) as UdonFloat;
  }
  static GammaToLinearSpace(value: UdonFloat): UdonFloat {
    return gammaToLinearSpace(Math.fround(value)) as UdonFloat;
  }
  static LinearToGammaSpace(value: UdonFloat): UdonFloat {
    return linearToGammaSpace(Math.fround(value)) as UdonFloat;
  }
  static PerlinNoise(x: UdonFloat, y: UdonFloat): UdonFloat {
    return perlinNoise(Math.fround(x), Math.fround(y)) as UdonFloat;
  }
  // No separate 1D algorithm: the Unity scripting reference page for Mathf.PerlinNoise1D defines it as PerlinNoise(x, 0).
  static PerlinNoise1D(x: UdonFloat): UdonFloat {
    return perlinNoise(Math.fround(x), 0) as UdonFloat;
  }
  static Round(value: UdonFloat): UdonFloat {
    return roundHalfEven(Math.fround(value)) as UdonFloat;
  }
  static RoundToInt(value: UdonFloat): UdonInt {
    return BigInt(mathfToInt(roundHalfEven(Math.fround(value)))) as UdonInt;
  }
  static Sin(value: UdonFloat): UdonFloat {
    return mathfSin(Math.fround(value)) as UdonFloat;
  }
  static Cos(value: UdonFloat): UdonFloat {
    return mathfCos(Math.fround(value)) as UdonFloat;
  }
  static Sqrt(value: UdonFloat): UdonFloat {
    return Math.fround(Math.sqrt(Math.fround(value))) as UdonFloat;
  }
  static Tan(value: UdonFloat): UdonFloat {
    return mathfTan(Math.fround(value)) as UdonFloat;
  }
  static SmoothStep(from: UdonFloat, to: UdonFloat, t: UdonFloat): UdonFloat {
    return mathfRule("smoothStep", from, to, t);
  }
  static MoveTowards(
    current: UdonFloat,
    target: UdonFloat,
    maxDelta: UdonFloat,
  ): UdonFloat {
    return mathfMoveTowards(
      Math.fround(current),
      Math.fround(target),
      Math.fround(maxDelta),
    ) as UdonFloat;
  }
  static InverseLerp(a: UdonFloat, b: UdonFloat, value: UdonFloat): UdonFloat {
    return mathfRule("inverseLerp", a, b, value);
  }
  static LerpUnclamped(a: UdonFloat, b: UdonFloat, t: UdonFloat): UdonFloat {
    return mathfRule("lerpUnclamped", a, b, t);
  }
  static Repeat(t: UdonFloat, length: UdonFloat): UdonFloat {
    return mathfRule("repeat", t, length);
  }
  static PingPong(t: UdonFloat, length: UdonFloat): UdonFloat {
    return mathfRule("pingPong", t, length);
  }
  static DeltaAngle(current: UdonFloat, target: UdonFloat): UdonFloat {
    return mathfRule("deltaAngle", current, target);
  }
  static LerpAngle(a: UdonFloat, b: UdonFloat, t: UdonFloat): UdonFloat {
    return mathfRule("lerpAngle", a, b, t);
  }
  static MoveTowardsAngle(
    current: UdonFloat,
    target: UdonFloat,
    maxDelta: UdonFloat,
  ): UdonFloat {
    return mathfRule("moveTowardsAngle", current, target, maxDelta);
  }
  static IsPowerOfTwo(value: UdonInt): boolean {
    return mathfIsPowerOfTwo(Number(value));
  }
  static NextPowerOfTwo(value: UdonInt): UdonInt {
    return BigInt(mathfNextPowerOfTwo(Number(value))) as UdonInt;
  }
  static ClosestPowerOfTwo(value: UdonInt): UdonInt {
    return BigInt(mathfClosestPowerOfTwo(Number(value))) as UdonInt;
  }
  static Approximately(a: UdonFloat, b: UdonFloat): boolean {
    return mathfRule("approximately", a, b) === 1;
  }
  static Atan2(y: UdonFloat, x: UdonFloat): UdonFloat {
    return mathfAtan2(Math.fround(y), Math.fround(x)) as UdonFloat;
  }
  static Atan(value: UdonFloat): UdonFloat {
    return mathfAtan(Math.fround(value)) as UdonFloat;
  }
  static Asin(value: UdonFloat): UdonFloat {
    return mathfAsin(Math.fround(value)) as UdonFloat;
  }
  static Acos(value: UdonFloat): UdonFloat {
    return mathfAcos(Math.fround(value)) as UdonFloat;
  }
  static Log(value: UdonFloat): UdonFloat;
  static Log(value: UdonFloat, newBase: UdonFloat): UdonFloat;
  static Log(value: UdonFloat, newBase?: UdonFloat): UdonFloat {
    if (newBase === undefined) return mathfLog(Math.fround(value)) as UdonFloat;
    return mathfLogBase(Math.fround(value), Math.fround(newBase)) as UdonFloat;
  }
  static Log10(value: UdonFloat): UdonFloat {
    return mathfLog10(Math.fround(value)) as UdonFloat;
  }
  static Exp(value: UdonFloat): UdonFloat {
    return mathfExp(Math.fround(value)) as UdonFloat;
  }
  static Sign(value: UdonFloat): UdonFloat {
    return mathfSign(Math.fround(value)) as UdonFloat;
  }
}

function colorFromNamedLanes(
  colorClass: typeof Color,
  [r, g, b, a]: readonly [number, number, number, number],
): Color {
  return new colorClass(float(r), float(g), float(b), float(a));
}

@UdonStub("UnityEngine.Color")
export class Color {
  r: UdonFloat;
  g: UdonFloat;
  b: UdonFloat;
  a: UdonFloat;

  constructor(
    r: UdonFloat,
    g: UdonFloat,
    b: UdonFloat,
    a: UdonFloat = float(1),
  ) {
    this.r = Math.fround(r) as UdonFloat;
    this.g = Math.fround(g) as UdonFloat;
    this.b = Math.fround(b) as UdonFloat;
    this.a = Math.fround(a) as UdonFloat;
  }

  static readonly white: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.white,
  );
  static readonly black: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.black,
  );
  static readonly red: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.red,
  );
  static readonly green: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.green,
  );
  static readonly blue: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.blue,
  );
  static readonly yellow: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.yellow,
  );
  static readonly cyan: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.cyan,
  );
  static readonly magenta: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.magenta,
  );
  static readonly gray: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.gray,
  );
  static readonly grey: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.grey,
  );
  static readonly clear: Color = colorFromNamedLanes(
    Color,
    COLOR_NAMED_LANES.clear,
  );

  static Lerp(a: Color, b: Color, t: UdonFloat): Color {
    const clamped = t < 0 ? 0 : t > 1 ? 1 : t;
    return Color.LerpUnclamped(a, b, clamped as UdonFloat);
  }

  static LerpUnclamped(a: Color, b: Color, t: UdonFloat): Color {
    const [r, g, bl, al] = colorLerpUnclampedOf(
      [a.r, a.g, a.b, a.a],
      [b.r, b.g, b.b, b.a],
      t,
    );
    return new Color(float(r), float(g), float(bl), float(al));
  }

  static HSVToRGB(h: UdonFloat, s: UdonFloat, v: UdonFloat): Color;
  static HSVToRGB(
    h: UdonFloat,
    s: UdonFloat,
    v: UdonFloat,
    hdr: boolean,
  ): Color;
  static HSVToRGB(h: UdonFloat, s: UdonFloat, v: UdonFloat, hdr = true): Color {
    const [r, g, b] = hsvToRgb(
      runtimeTarget(),
      Math.fround(h),
      Math.fround(s),
      Math.fround(v),
      hdr,
    );
    return new Color(float(r), float(g), float(b), float(1));
  }

  get grayscale(): UdonFloat {
    return colorGrayscaleOf([this.r, this.g, this.b, this.a]) as UdonFloat;
  }
  // Getters: an initializer would construct a Color for every Color and never finish.
  // Alpha is not converted.
  get gamma(): Color {
    return new Color(
      float(linearToGammaSpace(this.r)),
      float(linearToGammaSpace(this.g)),
      float(linearToGammaSpace(this.b)),
      this.a,
    );
  }
  get linear(): Color {
    return new Color(
      float(gammaToLinearSpace(this.r)),
      float(gammaToLinearSpace(this.g)),
      float(gammaToLinearSpace(this.b)),
      this.a,
    );
  }
  // Alpha is not compared. The comparison form decides NaN and signed zeros.
  get maxColorComponent(): UdonFloat {
    const rg = this.r > this.g ? this.r : this.g;
    return (rg > this.b ? rg : this.b) as UdonFloat;
  }

  /** .NET operator + as a method, one Color extern. */
  Add(other: Color): Color {
    return new Color(
      float(add32(this.r, other.r)),
      float(add32(this.g, other.g)),
      float(add32(this.b, other.b)),
      float(add32(this.a, other.a)),
    );
  }

  Subtract(other: Color): Color {
    return new Color(
      float(sub32(this.r, other.r)),
      float(sub32(this.g, other.g)),
      float(sub32(this.b, other.b)),
      float(sub32(this.a, other.a)),
    );
  }

  // Each channel is one binary32 operation; the scalar form and the Color form differ only in the right operand.
  Multiply(other: Color): Color;
  Multiply(scalar: UdonFloat): Color;
  Multiply(operand: Color | UdonFloat): Color {
    const lane = (x: number, i: "r" | "g" | "b" | "a"): number =>
      mul32(x, typeof operand === "number" ? operand : operand[i]);
    return new Color(
      float(lane(this.r, "r")),
      float(lane(this.g, "g")),
      float(lane(this.b, "b")),
      float(lane(this.a, "a")),
    );
  }

  Divide(scalar: UdonFloat): Color {
    return new Color(
      float(div32(this.r, scalar)),
      float(div32(this.g, scalar)),
      float(div32(this.b, scalar)),
      float(div32(this.a, scalar)),
    );
  }

  // Exact per channel, signed zeros equal. A NaN channel has no documented answer and is refused.
  Equals(other: Color): boolean {
    const same = (x: number, y: number): boolean => {
      if (Number.isNaN(x) || Number.isNaN(y)) {
        throw new UnmeasuredBehaviorError("Color.Equals with a NaN channel");
      }
      return x === y;
    };
    return (
      same(this.r, other.r) &&
      same(this.g, other.g) &&
      same(this.b, other.b) &&
      same(this.a, other.a)
    );
  }
}

@UdonStub("UnityEngine.Vector4")
export class Vector4 {
  x: UdonFloat;
  y: UdonFloat;
  z: UdonFloat;
  w: UdonFloat;

  constructor(x: UdonFloat, y: UdonFloat, z: UdonFloat, w: UdonFloat) {
    this.x = Math.fround(x) as UdonFloat;
    this.y = Math.fround(y) as UdonFloat;
    this.z = Math.fround(z) as UdonFloat;
    this.w = Math.fround(w) as UdonFloat;
  }

  Add(other: Vector4): Vector4 {
    return new Vector4(
      float(add32(this.x, other.x)),
      float(add32(this.y, other.y)),
      float(add32(this.z, other.z)),
      float(add32(this.w, other.w)),
    );
  }

  Subtract(other: Vector4): Vector4 {
    return new Vector4(
      float(sub32(this.x, other.x)),
      float(sub32(this.y, other.y)),
      float(sub32(this.z, other.z)),
      float(sub32(this.w, other.w)),
    );
  }

  Multiply(scalar: UdonFloat): Vector4 {
    return new Vector4(
      float(mul32(this.x, scalar)),
      float(mul32(this.y, scalar)),
      float(mul32(this.z, scalar)),
      float(mul32(this.w, scalar)),
    );
  }

  Divide(scalar: UdonFloat): Vector4 {
    return new Vector4(
      float(div32(this.x, scalar)),
      float(div32(this.y, scalar)),
      float(div32(this.z, scalar)),
      float(div32(this.w, scalar)),
    );
  }

  get magnitude(): UdonFloat {
    return magnitudeOf([this.x, this.y, this.z, this.w]) as UdonFloat;
  }

  // A getter, like Vector2.normalized: a field would construct another Vector4 while initializing.
  get normalized(): Vector4 {
    const [x = 0, y = 0, z = 0, w = 0] = normalizedOf([
      this.x,
      this.y,
      this.z,
      this.w,
    ]);
    return new Vector4(float(x), float(y), float(z), float(w));
  }

  get sqrMagnitude(): UdonFloat {
    return sqrMagnitudeOf([this.x, this.y, this.z, this.w]) as UdonFloat;
  }

  static Dot(a: Vector4, b: Vector4): UdonFloat {
    return dotOf([a.x, a.y, a.z, a.w], [b.x, b.y, b.z, b.w], () =>
      undocumentedMember("Vector4.Dot"),
    ) as UdonFloat;
  }

  static Distance(a: Vector4, b: Vector4): UdonFloat {
    return distanceOf([a.x, a.y, a.z, a.w], [b.x, b.y, b.z, b.w]) as UdonFloat;
  }

  static Scale(a: Vector4, b: Vector4): Vector4 {
    return new Vector4(
      float(mul32(a.x, b.x)),
      float(mul32(a.y, b.y)),
      float(mul32(a.z, b.z)),
      float(mul32(a.w, b.w)),
    );
  }

  static Lerp(a: Vector4, b: Vector4, t: UdonFloat): Vector4 {
    const [x = 0, y = 0, z = 0, w = 0] = lerpOf(
      [a.x, a.y, a.z, a.w],
      [b.x, b.y, b.z, b.w],
      t,
      true,
    );
    return new Vector4(float(x), float(y), float(z), float(w));
  }

  static LerpUnclamped(a: Vector4, b: Vector4, t: UdonFloat): Vector4 {
    const [x = 0, y = 0, z = 0, w = 0] = lerpOf(
      [a.x, a.y, a.z, a.w],
      [b.x, b.y, b.z, b.w],
      t,
      false,
    );
    return new Vector4(float(x), float(y), float(z), float(w));
  }

  static Max(a: Vector4, b: Vector4): Vector4 {
    return new Vector4(
      a.x > b.x ? a.x : b.x,
      a.y > b.y ? a.y : b.y,
      a.z > b.z ? a.z : b.z,
      a.w > b.w ? a.w : b.w,
    );
  }

  static Min(a: Vector4, b: Vector4): Vector4 {
    return new Vector4(
      a.x < b.x ? a.x : b.x,
      a.y < b.y ? a.y : b.y,
      a.z < b.z ? a.z : b.z,
      a.w < b.w ? a.w : b.w,
    );
  }

  static MoveTowards(
    current: Vector4,
    target: Vector4,
    maxDistanceDelta: UdonFloat,
  ): Vector4 {
    const [x = 0, y = 0, z = 0, w = 0] = moveTowardsOf(
      [current.x, current.y, current.z, current.w],
      [target.x, target.y, target.z, target.w],
      maxDistanceDelta,
    );
    return new Vector4(float(x), float(y), float(z), float(w));
  }

  static Project(a: Vector4, b: Vector4): Vector4 {
    const [x = 0, y = 0, z = 0, w = 0] = projectOf(
      [a.x, a.y, a.z, a.w],
      [b.x, b.y, b.z, b.w],
    );
    return new Vector4(float(x), float(y), float(z), float(w));
  }

  static readonly zero: Vector4 = new Vector4(
    float(0),
    float(0),
    float(0),
    float(0),
  );
  static readonly one: Vector4 = new Vector4(
    float(1),
    float(1),
    float(1),
    float(1),
  );
  static readonly positiveInfinity: Vector4 = new Vector4(
    float(Number.POSITIVE_INFINITY),
    float(Number.POSITIVE_INFINITY),
    float(Number.POSITIVE_INFINITY),
    float(Number.POSITIVE_INFINITY),
  );
  static readonly negativeInfinity: Vector4 = new Vector4(
    float(Number.NEGATIVE_INFINITY),
    float(Number.NEGATIVE_INFINITY),
    float(Number.NEGATIVE_INFINITY),
    float(Number.NEGATIVE_INFINITY),
  );
}

function lanesOf(q: Quaternion): [number, number, number, number] {
  return [q.x, q.y, q.z, q.w];
}

@UdonStub("UnityEngine.Quaternion")
export class Quaternion {
  x: UdonFloat;
  y: UdonFloat;
  z: UdonFloat;
  w: UdonFloat;

  constructor(x: UdonFloat, y: UdonFloat, z: UdonFloat, w: UdonFloat) {
    this.x = Math.fround(x) as UdonFloat;
    this.y = Math.fround(y) as UdonFloat;
    this.z = Math.fround(z) as UdonFloat;
    this.w = Math.fround(w) as UdonFloat;
  }

  static readonly identity: Quaternion = new Quaternion(
    float(0),
    float(0),
    float(0),
    float(1),
  );

  static Euler(euler: Vector3): Quaternion;
  static Euler(x: UdonFloat, y: UdonFloat, z: UdonFloat): Quaternion;
  static Euler(
    x: Vector3 | UdonFloat,
    y?: UdonFloat,
    z?: UdonFloat,
  ): Quaternion {
    const lanes =
      typeof x === "object"
        ? quaternionEulerOf(x.x, x.y, x.z)
        : quaternionEulerOf(
            Math.fround(x),
            Math.fround(y as number),
            Math.fround(z as number),
          );
    return new Quaternion(
      ...(lanes as [UdonFloat, UdonFloat, UdonFloat, UdonFloat]),
    );
  }

  static Lerp(a: Quaternion, b: Quaternion, t: UdonFloat): Quaternion {
    return new Quaternion(
      ...(quaternionLerpOf(
        lanesOf(a),
        lanesOf(b),
        Math.fround(t),
        true,
        runtimeTarget(),
      ) as [UdonFloat, UdonFloat, UdonFloat, UdonFloat]),
    );
  }

  static Slerp(_a: Quaternion, _b: Quaternion, _t: UdonFloat): Quaternion {
    throw undocumentedMember("Quaternion.Slerp");
  }

  static LerpUnclamped(a: Quaternion, b: Quaternion, t: UdonFloat): Quaternion {
    return new Quaternion(
      ...(quaternionLerpOf(
        lanesOf(a),
        lanesOf(b),
        Math.fround(t),
        false,
        runtimeTarget(),
      ) as [UdonFloat, UdonFloat, UdonFloat, UdonFloat]),
    );
  }

  static SlerpUnclamped(
    _a: Quaternion,
    _b: Quaternion,
    _t: UdonFloat,
  ): Quaternion {
    throw undocumentedMember("Quaternion.SlerpUnclamped");
  }

  static FromToRotation(
    fromDirection: Vector3,
    toDirection: Vector3,
  ): Quaternion {
    const [x, y, z, w] = fromToRotationOf(
      [fromDirection.x, fromDirection.y, fromDirection.z],
      [toDirection.x, toDirection.y, toDirection.z],
    );
    return new Quaternion(float(x), float(y), float(z), float(w));
  }

  static Angle(a: Quaternion, b: Quaternion): UdonFloat {
    return quaternionAngleOf(
      lanesOf(a),
      lanesOf(b),
      runtimeTarget(),
    ) as UdonFloat;
  }

  static AngleAxis(_angle: UdonFloat, _axis: Vector3): Quaternion {
    throw undocumentedMember("Quaternion.AngleAxis");
  }

  static RotateTowards(
    _from: Quaternion,
    _to: Quaternion,
    _maxDegreesDelta: UdonFloat,
  ): Quaternion {
    throw undocumentedMember("Quaternion.RotateTowards");
  }

  static Normalize(q: Quaternion): Quaternion {
    return new Quaternion(
      ...(quaternionNormalizeOf(lanesOf(q), runtimeTarget()) as [
        UdonFloat,
        UdonFloat,
        UdonFloat,
        UdonFloat,
      ]),
    );
  }

  get normalized(): Quaternion {
    return Quaternion.Normalize(this);
  }

  static LookRotation(forward: Vector3, upwards?: Vector3): Quaternion {
    const [x, y, z, w] = lookRotationOf(
      [forward.x, forward.y, forward.z],
      upwards === undefined ? undefined : [upwards.x, upwards.y, upwards.z],
    );
    return new Quaternion(float(x), float(y), float(z), float(w));
  }

  static Inverse(rotation: Quaternion): Quaternion {
    // The conjugate is the inverse of a unit quaternion only; the page states no result for any other input.
    const length = Math.hypot(rotation.x, rotation.y, rotation.z, rotation.w);
    if (!(Math.abs(length - 1) <= UNIT_LENGTH_TOLERANCE)) {
      throw undocumentedMember("Quaternion.Inverse of a non-unit quaternion");
    }
    return new Quaternion(
      float(-rotation.x),
      float(-rotation.y),
      float(-rotation.z),
      rotation.w,
    );
  }

  static Dot(a: Quaternion, b: Quaternion): UdonFloat {
    return quaternionDotOf(
      lanesOf(a),
      lanesOf(b),
      runtimeTarget(),
    ) as UdonFloat;
  }

  get eulerAngles(): Vector3 {
    throw undocumentedMember("Quaternion.eulerAngles read");
  }

  Multiply(other: Quaternion): Quaternion;
  Multiply(vector: Vector3): Vector3;
  Multiply(operand: Quaternion | Vector3): Quaternion | Vector3 {
    if (operand instanceof Quaternion) {
      throw undocumentedMember("Quaternion * Quaternion");
    }
    const lanes = rotateVectorOf(
      [this.x, this.y, this.z, this.w],
      [operand.x, operand.y, operand.z],
      runtimeTarget(),
    );
    return new Vector3(...(lanes as [UdonFloat, UdonFloat, UdonFloat]));
  }

  Equals(other: Quaternion): boolean {
    const mine = lanesOf(this);
    const theirs = lanesOf(other);
    if (
      mine.some(
        (v, i) =>
          v !== theirs[i] && !Number.isNaN(v) && !Number.isNaN(theirs[i]),
      )
    ) {
      return false;
    }
    // A NaN lane has no documented answer when no other lane differs, so that case is refused, as for `Color.Equals`.
    if ([...mine, ...theirs].some(Number.isNaN)) {
      throw new UnmeasuredBehaviorError("Quaternion.Equals with a NaN lane");
    }
    return true;
  }
}

// Signature strings in this file follow the naming rule noted at the top of UdonBehaviour.ts.
@UdonStub("UnityEngine.Debug")
export class Debug {
  @UdonExtern({
    signature: "UnityEngineDebug.__Log__SystemObject__SystemVoid",
  })
  static Log(_message: unknown): void {}

  @UdonExtern({
    signature: "UnityEngineDebug.__LogWarning__SystemObject__SystemVoid",
  })
  static LogWarning(_message: unknown): void {}

  @UdonExtern({
    signature: "UnityEngineDebug.__LogError__SystemObject__SystemVoid",
  })
  static LogError(_message: unknown): void {}
}

@UdonStub("UnityEngine.Collider")
// providesContacts (off) is the default the Manual page https://docs.unity3d.com/Manual/class-BoxCollider.html states. `enabled` and `name`
// answer true and "" with no page behind them. isTrigger, hasModifiableContacts and layerOverridePriority refuse.
export class Collider extends Component {
  enabled: boolean = true;
  declare isTrigger: boolean;
  providesContacts: boolean = false;
  declare hasModifiableContacts: boolean;
  declare layerOverridePriority: UdonInt;
  name: string | null = "";
}

refuseProperties(Collider, [
  "isTrigger",
  "hasModifiableContacts",
  "layerOverridePriority",
]);

@UdonStub("UnityEngine.BoxCollider")
export class BoxCollider extends Collider {
  declare size: Vector3;
  declare center: Vector3;
}

refuseProperties(BoxCollider, ["size", "center"]);

// The public Unity Manual page for the component (https://docs.unity3d.com/Manual/class-Camera.html) states no default value, so every property of it refuses except `enabled` (true) and `name` (""), which answer without a page behind them.
@UdonStub("UnityEngine.Camera")
export class Camera extends Component {
  declare cameraType: CameraType;
  declare clearFlags: CameraClearFlags;
  declare depthTextureMode: DepthTextureMode;
  declare gateFit: CameraGateFitMode;
  declare opaqueSortMode: OpaqueSortMode;
  declare renderingPath: RenderingPath;
  declare stereoTargetEye: StereoTargetEyeMask;
  declare transparencySortMode: TransparencySortMode;
  enabled: boolean = true;
  declare fieldOfView: UdonFloat;
  declare nearClipPlane: UdonFloat;
  declare farClipPlane: UdonFloat;
  declare orthographic: boolean;
  declare orthographicSize: UdonFloat;
  name: string | null = "";
  declare allowHDR: boolean;
  declare allowMSAA: boolean;
  declare backgroundColor: Color;
  declare depth: UdonFloat;
  declare cullingMask: UdonInt;
  declare eventMask: UdonInt;
  declare useOcclusionCulling: boolean;
  declare layerCullSpherical: boolean;
  declare clearStencilAfterLightingPass: boolean;
  declare forceIntoRenderTexture: boolean;
  declare useJitteredProjectionMatrixForTransparentRendering: boolean;
  declare targetDisplay: UdonInt;
  declare iso: UdonInt;
  declare bladeCount: UdonInt;
  declare aperture: UdonFloat;
  declare focusDistance: UdonFloat;
  declare shutterSpeed: UdonFloat;
  declare barrelClipping: UdonFloat;
  declare anamorphism: UdonFloat;
  declare stereoConvergence: UdonFloat;
  declare stereoSeparation: UdonFloat;
  declare curvature: Vector2;
  declare transparencySortAxis: Vector3;
  declare readonly velocity: Vector3;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
}

refuseProperties(Camera, [
  "velocity",
  "cameraType",
  "clearFlags",
  "gateFit",
  "opaqueSortMode",
  "renderingPath",
  "stereoTargetEye",
  "transparencySortMode",
  "nearClipPlane",
  "farClipPlane",
  "orthographic",
  "orthographicSize",
  "allowHDR",
  "allowMSAA",
  "depth",
  "cullingMask",
  "eventMask",
  "useOcclusionCulling",
  "layerCullSpherical",
  "clearStencilAfterLightingPass",
  "forceIntoRenderTexture",
  "useJitteredProjectionMatrixForTransparentRendering",
  "targetDisplay",
  "stereoConvergence",
  "stereoSeparation",
]);

refuseProperties(Camera, [
  "iso",
  "bladeCount",
  "aperture",
  "focusDistance",
  "shutterSpeed",
  "barrelClipping",
  "anamorphism",
  "curvature",
  "transparencySortAxis",
  "fieldOfView",
  "backgroundColor",
  "depthTextureMode",
]);

// The initial values below are the ones the Unity Manual page https://docs.unity3d.com/Manual/class-Light.html states (Bias 0.05, Normal Bias 0.4, Near Plane 0.2); every other property refuses except `enabled` (true) and `name` (""), which answer without a page behind them.
@UdonStub("UnityEngine.Light")
export class Light extends Component {
  declare lightShadowCasterMode: LightShadowCasterMode;
  declare renderMode: LightRenderMode;
  declare shadowResolution: LightShadowResolution;
  declare shadows: LightShadows;
  declare type: LightType;
  enabled: boolean = true;
  declare intensity: UdonFloat;
  declare range: UdonFloat;
  declare color: Color;
  name: string | null = "";
  declare bounceIntensity: UdonFloat;
  declare colorTemperature: UdonFloat;
  declare useColorTemperature: boolean;
  declare cullingMask: UdonInt;
  shadowBias: UdonFloat = 0.05 as UdonFloat;
  shadowNormalBias: UdonFloat = 0.4 as UdonFloat;
  shadowNearPlane: UdonFloat = 0.2 as UdonFloat;
  declare shadowStrength: UdonFloat;
  declare spotAngle: UdonFloat;
  declare cookieSize: UdonFloat;
  declare shadowCustomResolution: UdonInt;
  declare useBoundingSphereOverride: boolean;
  declare useShadowMatrixOverride: boolean;
  declare useViewFrustumForShadowCasterCull: boolean;
  declare boundingSphereOverride: Vector4;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
}

refuseProperties(Light, [
  "lightShadowCasterMode",
  "renderMode",
  "shadowResolution",
  "shadows",
  "bounceIntensity",
  "colorTemperature",
  "useColorTemperature",
  "cullingMask",
  "shadowCustomResolution",
  "useBoundingSphereOverride",
  "useShadowMatrixOverride",
  "useViewFrustumForShadowCasterCull",
]);

refuseProperties(Light, [
  "boundingSphereOverride",
  "intensity",
  "range",
  "type",
  "color",
]);

refuseProperties(Light, ["shadowStrength", "spotAngle", "cookieSize"]);

// The initial values below are the ones the Unity Manual page https://docs.unity3d.com/Manual/class-Rigidbody.html states (Collision Detection Discrete, Interpolate None, Is Kinematic off, Use Gravity on); every other property refuses except `name` (""), which answers without a page behind it.
@UdonStub("UnityEngine.Rigidbody")
export class Rigidbody extends Component {
  collisionDetectionMode: CollisionDetectionMode =
    CollisionDetectionMode.Discrete;
  declare constraints: RigidbodyConstraints;
  interpolation: RigidbodyInterpolation = RigidbodyInterpolation.None;
  isKinematic: boolean = false;
  useGravity: boolean = true;
  declare mass: UdonFloat;
  declare linearVelocity: Vector3;
  declare angularVelocity: Vector3;
  declare maxAngularVelocity: UdonFloat;
  declare maxLinearVelocity: UdonFloat;
  declare linearDamping: UdonFloat;
  declare angularDamping: UdonFloat;
  declare detectCollisions: boolean;
  declare freezeRotation: boolean;
  declare maxDepenetrationVelocity: UdonFloat;
  declare solverIterations: UdonInt;
  declare solverVelocityIterations: UdonInt;
  declare automaticCenterOfMass: boolean;
  declare automaticInertiaTensor: boolean;
  name: string | null = "";
  AddForce(_force: Vector3, _mode?: ForceMode): void {}
}

refuseProperties(Rigidbody, [
  "detectCollisions",
  "maxDepenetrationVelocity",
  "automaticCenterOfMass",
  "automaticInertiaTensor",
]);

refuseProperties(Rigidbody, ["constraints", "freezeRotation"]);

refuseProperties(Rigidbody, ["maxAngularVelocity", "maxLinearVelocity"]);

refuseProperties(Rigidbody, ["mass", "linearVelocity", "angularVelocity"]);

refuseProperties(Rigidbody, [
  "linearDamping",
  "angularDamping",
  "solverIterations",
  "solverVelocityIterations",
]);

export enum ParticleSystemScalingMode {
  Hierarchy = 0,
  Local = 1,
  Shape = 2,
}

export enum ParticleSystemSimulationSpace {
  Local = 0,
  World = 1,
  Custom = 2,
}

export enum ParticleSystemStopAction {
  None = 0,
  Disable = 1,
  Destroy = 2,
  Callback = 3,
}

export enum ParticleSystemCullingMode {
  Automatic = 0,
  PauseAndCatchup = 1,
  Pause = 2,
  AlwaysSimulate = 3,
}

export enum ParticleSystemEmitterVelocityMode {
  Transform = 0,
  Rigidbody = 1,
  Custom = 2,
}

export enum ParticleSystemRingBufferMode {
  Disabled = 0,
  PauseUntilReplaced = 1,
  LoopUntilReplaced = 2,
}

export enum ParticleSystemGravitySource {
  Physics3D = 0,
  Physics2D = 1,
}

export enum ParticleSystemStopBehavior {
  StopEmittingAndClear = 0,
  StopEmitting = 1,
}

// The public documentation does not define the defaults, clamps and play/emit state machine of a particle system, so
// every member refuses.
@UdonStub("UnityEngine.ParticleSystem.MainModule")
export class ParticleSystemMainModule {
  declare duration: UdonFloat;
  declare simulationSpeed: UdonFloat;
  declare gravityModifierMultiplier: UdonFloat;
  declare startDelayMultiplier: UdonFloat;
  declare startLifetimeMultiplier: UdonFloat;
  declare startSpeedMultiplier: UdonFloat;
  declare startSizeXMultiplier: UdonFloat;
  declare startSizeMultiplier: UdonFloat;
  declare startSizeYMultiplier: UdonFloat;
  declare startSizeZMultiplier: UdonFloat;
  declare startRotationXMultiplier: UdonFloat;
  declare startRotationYMultiplier: UdonFloat;
  declare startRotationZMultiplier: UdonFloat;
  declare startRotationMultiplier: UdonFloat;
  declare flipRotation: UdonFloat;
  declare loop: boolean;
  declare prewarm: boolean;
  declare playOnAwake: boolean;
  declare useUnscaledTime: boolean;
  declare startRotation3D: boolean;
  declare startSize3D: boolean;
  declare maxParticles: UdonInt;
  declare scalingMode: ParticleSystemScalingMode;
  declare simulationSpace: ParticleSystemSimulationSpace;
  declare stopAction: ParticleSystemStopAction;
  declare cullingMode: ParticleSystemCullingMode;
  declare emitterVelocityMode: ParticleSystemEmitterVelocityMode;
  declare ringBufferMode: ParticleSystemRingBufferMode;
  declare gravitySource: ParticleSystemGravitySource;
  declare emitterVelocity: Vector3;
  declare ringBufferLoopRange: Vector2;
}

refuseProperties(ParticleSystemMainModule, [
  "duration",
  "simulationSpeed",
  "gravityModifierMultiplier",
  "startDelayMultiplier",
  "startLifetimeMultiplier",
  "startSpeedMultiplier",
  "startSizeXMultiplier",
  "startSizeMultiplier",
  "startSizeYMultiplier",
  "startSizeZMultiplier",
  "startRotationXMultiplier",
  "startRotationYMultiplier",
  "startRotationZMultiplier",
  "startRotationMultiplier",
  "flipRotation",
  "loop",
  "prewarm",
  "playOnAwake",
  "useUnscaledTime",
  "startRotation3D",
  "startSize3D",
  "maxParticles",
  "scalingMode",
  "simulationSpace",
  "stopAction",
  "cullingMode",
  "emitterVelocityMode",
  "ringBufferMode",
  "gravitySource",
  "emitterVelocity",
  "ringBufferLoopRange",
]);

@UdonStub("UnityEngine.ParticleSystem")
export class ParticleSystem extends Component {
  declare readonly main: ParticleSystemMainModule;
  declare readonly isPlaying: boolean;
  declare readonly isPaused: boolean;
  declare readonly isStopped: boolean;
  declare readonly isEmitting: boolean;
  declare readonly particleCount: UdonInt;
  declare readonly time: UdonFloat;

  Play(): void;
  Play(_withChildren: boolean): void;
  Play(_withChildren?: boolean): void {
    throw undocumentedMember("ParticleSystem.Play");
  }

  Pause(): void;
  Pause(_withChildren: boolean): void;
  Pause(_withChildren?: boolean): void {
    throw undocumentedMember("ParticleSystem.Pause");
  }

  Stop(): void;
  Stop(_withChildren: boolean): void;
  Stop(_withChildren: boolean, _stopBehavior: ParticleSystemStopBehavior): void;
  Stop(
    _withChildren?: boolean,
    _stopBehavior?: ParticleSystemStopBehavior,
  ): void {
    throw undocumentedMember("ParticleSystem.Stop");
  }

  Clear(): void;
  Clear(_withChildren: boolean): void;
  Clear(_withChildren?: boolean): void {
    throw undocumentedMember("ParticleSystem.Clear");
  }

  Emit(_count: UdonInt): void {
    throw undocumentedMember("ParticleSystem.Emit");
  }

  IsAlive(): boolean;
  IsAlive(_withChildren: boolean): boolean;
  IsAlive(_withChildren?: boolean): boolean {
    throw undocumentedMember("ParticleSystem.IsAlive");
  }
}

refuseProperties(ParticleSystem, [
  "main",
  "isPlaying",
  "isPaused",
  "isStopped",
  "isEmitting",
  "particleCount",
  "time",
]);

@UdonStub("UnityEngine.MeshRenderer")
export class MeshRenderer extends Renderer {}

@UdonStub("UnityEngine.MeshFilter")
export class MeshFilter extends Component {}

// The public documentation does not define the defaults and rules of these components and of the layout model of
// RectTransform, and UI components are outside the compiled core, so every member refuses.

@UdonStub("UnityEngine.Canvas")
export class Canvas extends Component {
  declare enabled: boolean;
  declare overrideSorting: boolean;
  declare readonly isActiveAndEnabled: boolean;
  declare sortingOrder: UdonInt;
}

refuseProperties(Canvas, [
  "enabled",
  "overrideSorting",
  "isActiveAndEnabled",
  "sortingOrder",
]);

@UdonStub("UnityEngine.CanvasGroup")
export class CanvasGroup extends Component {
  declare enabled: boolean;
  declare readonly isActiveAndEnabled: boolean;
  declare alpha: UdonFloat;
  declare interactable: boolean;
  declare blocksRaycasts: boolean;
}

refuseProperties(CanvasGroup, [
  "enabled",
  "isActiveAndEnabled",
  "alpha",
  "interactable",
  "blocksRaycasts",
]);

@UdonStub("UnityEngine.UI.Button")
export class Button extends Component {
  declare transition: SelectableTransition;
  declare interactable: boolean;
  declare enabled: boolean;
  declare name: string | null;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(Button, [
  "transition",
  "interactable",
  "enabled",
  "name",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.Text")
export class UIText extends Component {
  declare alignment: TextAnchor;
  declare fontStyle: FontStyle;
  declare horizontalOverflow: HorizontalWrapMode;
  declare verticalOverflow: VerticalWrapMode;
  declare text: string | null;
  declare color: Color;
  declare fontSize: UdonInt;
  declare enabled: boolean;
  declare lineSpacing: UdonFloat;
  declare resizeTextForBestFit: boolean;
  declare resizeTextMinSize: UdonInt;
  declare resizeTextMaxSize: UdonInt;
  declare supportRichText: boolean;
  declare alignByGeometry: boolean;
  declare raycastTarget: boolean;
  declare maskable: boolean;
  declare name: string | null;
  declare readonly depth: UdonInt;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(UIText, [
  "alignment",
  "fontStyle",
  "horizontalOverflow",
  "verticalOverflow",
  "text",
  "color",
  "fontSize",
  "enabled",
  "lineSpacing",
  "resizeTextForBestFit",
  "resizeTextMinSize",
  "resizeTextMaxSize",
  "supportRichText",
  "alignByGeometry",
  "raycastTarget",
  "maskable",
  "name",
  "depth",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.Dropdown")
export class UIDropdown extends Component {
  declare transition: SelectableTransition;
  declare value: UdonInt;
  declare alphaFadeSpeed: UdonFloat;
  declare interactable: boolean;
  declare enabled: boolean;
  declare name: string | null;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(UIDropdown, [
  "transition",
  "value",
  "alphaFadeSpeed",
  "interactable",
  "enabled",
  "name",
  "isActiveAndEnabled",
]);

// The value rule of a TMP dropdown is not defined by the public documentation, so it refuses. Its options are write-only to a program (`options` is a `List`, a type with no Udon member).
@UdonStub("TMPro.TMP_Dropdown")
export class TMP_Dropdown extends Component {
  enabled: boolean = true;

  get value(): UdonInt {
    throw undocumentedMember("TMP_Dropdown.value read");
  }

  set value(_input: UdonInt) {
    throw undocumentedMember("TMP_Dropdown.value write");
  }

  SetValueWithoutNotify(_input: UdonInt): void {
    throw undocumentedMember("TMP_Dropdown.SetValueWithoutNotify");
  }

  ClearOptions(): void {
    throw undocumentedMember("TMP_Dropdown.ClearOptions");
  }

  // The caption the scene wires to the dropdown and the list `Show` builds are not modeled (known gaps).
  RefreshShownValue(): void {}
  Show(): void {}
  Hide(): void {}
}

// Members: https://docs.unity3d.com/Packages/com.unity.ugui@2.0/api/TMPro.TMP_InputField.html
@UdonStub("TMPro.TMP_InputField")
export class TMP_InputField extends Component {
  SetTextWithoutNotify(_input: string): void {
    throw undocumentedMember("TMP_InputField.SetTextWithoutNotify");
  }
}

@UdonStub("UnityEngine.UI.InputField")
export class InputField extends Component {
  declare characterValidation: InputFieldCharacterValidation;
  declare contentType: InputFieldContentType;
  declare inputType: InputFieldInputType;
  declare lineType: InputFieldLineType;
  declare transition: SelectableTransition;
  declare text: string | null;
  declare characterLimit: UdonInt;
  declare readOnly: boolean;
  declare caretWidth: UdonInt;
  declare caretBlinkRate: UdonFloat;
  declare customCaretColor: boolean;
  declare caretColor: Color;
  declare selectionColor: Color;
  declare shouldActivateOnSelect: boolean;
  declare interactable: boolean;
  declare enabled: boolean;
  declare name: string | null;
  declare readonly multiLine: boolean;
  declare readonly isFocused: boolean;
  declare readonly wasCanceled: boolean;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(InputField, [
  "characterValidation",
  "contentType",
  "inputType",
  "lineType",
  "transition",
  "text",
  "characterLimit",
  "readOnly",
  "caretWidth",
  "caretBlinkRate",
  "customCaretColor",
  "caretColor",
  "selectionColor",
  "shouldActivateOnSelect",
  "interactable",
  "enabled",
  "name",
  "multiLine",
  "isFocused",
  "wasCanceled",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.Toggle")
export class Toggle extends Component {
  declare transition: SelectableTransition;
  declare isOn: boolean;
  declare interactable: boolean;
  declare enabled: boolean;
  declare name: string | null;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(Toggle, [
  "transition",
  "isOn",
  "interactable",
  "enabled",
  "name",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.Slider")
export class Slider extends Component {
  declare direction: SliderDirection;
  declare transition: SelectableTransition;
  declare value: UdonFloat;
  declare minValue: UdonFloat;
  declare maxValue: UdonFloat;
  declare interactable: boolean;
  declare normalizedValue: UdonFloat;
  declare wholeNumbers: boolean;
  declare enabled: boolean;
  declare name: string | null;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(Slider, [
  "direction",
  "transition",
  "value",
  "minValue",
  "maxValue",
  "interactable",
  "normalizedValue",
  "wholeNumbers",
  "enabled",
  "name",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.Image")
export class Image extends Component {
  declare fillMethod: ImageFillMethod;
  declare type: ImageType;
  declare color: Color;
  declare fillAmount: UdonFloat;
  declare enabled: boolean;
  declare preserveAspect: boolean;
  declare fillCenter: boolean;
  declare fillClockwise: boolean;
  declare fillOrigin: UdonInt;
  declare alphaHitTestMinimumThreshold: UdonFloat;
  declare pixelsPerUnitMultiplier: UdonFloat;
  declare useSpriteMesh: boolean;
  declare raycastTarget: boolean;
  declare maskable: boolean;
  declare name: string | null;
  declare readonly depth: UdonInt;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(Image, [
  "fillMethod",
  "type",
  "color",
  "fillAmount",
  "enabled",
  "preserveAspect",
  "fillCenter",
  "fillClockwise",
  "fillOrigin",
  "alphaHitTestMinimumThreshold",
  "pixelsPerUnitMultiplier",
  "useSpriteMesh",
  "raycastTarget",
  "maskable",
  "name",
  "depth",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.Scrollbar")
export class Scrollbar extends Component {
  declare direction: ScrollbarDirection;
  declare transition: SelectableTransition;
  declare value: UdonFloat;
  declare size: UdonFloat;
  declare numberOfSteps: UdonInt;
  declare interactable: boolean;
  declare enabled: boolean;
  declare name: string | null;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(Scrollbar, [
  "direction",
  "transition",
  "value",
  "size",
  "numberOfSteps",
  "interactable",
  "enabled",
  "name",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.ScrollRect")
export class ScrollRect extends Component {
  declare horizontalScrollbarVisibility: ScrollRectScrollbarVisibility;
  declare movementType: ScrollRectMovementType;
  declare verticalScrollbarVisibility: ScrollRectScrollbarVisibility;
  declare horizontal: boolean;
  declare vertical: boolean;
  declare inertia: boolean;
  declare elasticity: UdonFloat;
  declare decelerationRate: UdonFloat;
  declare scrollSensitivity: UdonFloat;
  declare horizontalScrollbarSpacing: UdonFloat;
  declare verticalScrollbarSpacing: UdonFloat;
  declare velocity: Vector2;
  declare enabled: boolean;
  declare name: string | null;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(ScrollRect, [
  "horizontalScrollbarVisibility",
  "movementType",
  "verticalScrollbarVisibility",
  "horizontal",
  "vertical",
  "inertia",
  "elasticity",
  "decelerationRate",
  "scrollSensitivity",
  "horizontalScrollbarSpacing",
  "verticalScrollbarSpacing",
  "velocity",
  "enabled",
  "name",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.ToggleGroup")
export class ToggleGroup extends Component {
  declare allowSwitchOff: boolean;
  declare enabled: boolean;
  declare name: string | null;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(ToggleGroup, [
  "allowSwitchOff",
  "enabled",
  "name",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.UI.RawImage")
export class RawImage extends Component {
  declare enabled: boolean;
  declare name: string | null;
  declare raycastTarget: boolean;
  declare maskable: boolean;
  declare readonly depth: UdonInt;
  declare readonly isActiveAndEnabled: boolean;
}

refuseProperties(RawImage, [
  "enabled",
  "name",
  "raycastTarget",
  "maskable",
  "depth",
  "isActiveAndEnabled",
]);

@UdonStub("UnityEngine.RectTransform")
export class RectTransform extends Transform {
  declare anchoredPosition: Vector2;
  declare sizeDelta: Vector2;
  declare anchorMin: Vector2;
  declare anchorMax: Vector2;
  declare pivot: Vector2;
  declare offsetMin: Vector2;
  declare offsetMax: Vector2;

  override get localPosition(): Vector3 {
    throw undocumentedMember("RectTransform.localPosition read");
  }

  override set localPosition(_value: Vector3) {
    throw undocumentedMember("RectTransform.localPosition write");
  }

  override get position(): Vector3 {
    throw undocumentedMember("RectTransform.position read");
  }

  override set position(_value: Vector3) {
    throw undocumentedMember("RectTransform.position write");
  }

  override SetParent(parent: Transform | null): void;
  override SetParent(
    parent: Transform | null,
    worldPositionStays: boolean,
  ): void;
  override SetParent(
    _parent: Transform | null,
    _worldPositionStays?: boolean,
  ): void {
    throw undocumentedMember("RectTransform.SetParent");
  }
}

refuseProperties(RectTransform, [
  "anchoredPosition",
  "sizeDelta",
  "anchorMin",
  "anchorMax",
  "pivot",
  "offsetMin",
  "offsetMax",
]);

@UdonStub("UnityEngine.Vector2")
export class Vector2 {
  x: UdonFloat;
  y: UdonFloat;
  get magnitude(): UdonFloat {
    return magnitudeOf([this.x, this.y]) as UdonFloat;
  }

  // A getter, like Vector3.normalized: a field would construct another Vector2 while initializing.
  get normalized(): Vector2 {
    const [x = 0, y = 0] = normalizedOf([this.x, this.y]);
    return new Vector2(float(x), float(y));
  }

  Add(other: Vector2): Vector2 {
    return new Vector2(
      float(add32(this.x, other.x)),
      float(add32(this.y, other.y)),
    );
  }

  Subtract(other: Vector2): Vector2 {
    return new Vector2(
      float(sub32(this.x, other.x)),
      float(sub32(this.y, other.y)),
    );
  }

  Multiply(scalar: UdonFloat): Vector2 {
    return new Vector2(
      float(mul32(this.x, scalar)),
      float(mul32(this.y, scalar)),
    );
  }

  Dot(other: Vector2): UdonFloat {
    return dotOf([this.x, this.y], [other.x, other.y], () =>
      undocumentedMember("Vector2.Dot"),
    ) as UdonFloat;
  }

  Distance(other: Vector2): UdonFloat {
    return distanceOf([this.x, this.y], [other.x, other.y]) as UdonFloat;
  }

  Scale(other: Vector2): Vector2 {
    return new Vector2(
      float(mul32(this.x, other.x)),
      float(mul32(this.y, other.y)),
    );
  }

  Lerp(other: Vector2, t: UdonFloat): Vector2 {
    const [x = 0, y = 0] = lerpOf(
      [this.x, this.y],
      [other.x, other.y],
      t,
      true,
    );
    return new Vector2(float(x), float(y));
  }

  get sqrMagnitude(): UdonFloat {
    return sqrMagnitudeOf([this.x, this.y]) as UdonFloat;
  }

  // biome-ignore lint/suspicious/useAdjacentOverloadSignatures: static and instance members are different members of the class.
  static Dot(a: Vector2, b: Vector2): UdonFloat {
    return dotOf([a.x, a.y], [b.x, b.y], () =>
      undocumentedMember("Vector2.Dot"),
    ) as UdonFloat;
  }

  static Distance(a: Vector2, b: Vector2): UdonFloat {
    return distanceOf([a.x, a.y], [b.x, b.y]) as UdonFloat;
  }

  static Lerp(a: Vector2, b: Vector2, t: UdonFloat): Vector2 {
    const [x = 0, y = 0] = lerpOf([a.x, a.y], [b.x, b.y], t, true);
    return new Vector2(float(x), float(y));
  }

  static Angle(from: Vector2, to: Vector2): UdonFloat {
    return angleOf([from.x, from.y], [to.x, to.y]) as UdonFloat;
  }

  static ClampMagnitude(v: Vector2, maxLength: UdonFloat): Vector2 {
    const [x = 0, y = 0] = clampMagnitudeOf([v.x, v.y], maxLength);
    return new Vector2(float(x), float(y));
  }

  static LerpUnclamped(a: Vector2, b: Vector2, t: UdonFloat): Vector2 {
    const [x = 0, y = 0] = lerpOf([a.x, a.y], [b.x, b.y], t, false);
    return new Vector2(float(x), float(y));
  }

  static Max(a: Vector2, b: Vector2): Vector2 {
    return new Vector2(a.x > b.x ? a.x : b.x, a.y > b.y ? a.y : b.y);
  }

  static Min(a: Vector2, b: Vector2): Vector2 {
    return new Vector2(a.x < b.x ? a.x : b.x, a.y < b.y ? a.y : b.y);
  }

  static MoveTowards(
    current: Vector2,
    target: Vector2,
    maxDistanceDelta: UdonFloat,
  ): Vector2 {
    const [x = 0, y = 0] = moveTowardsOf(
      [current.x, current.y],
      [target.x, target.y],
      maxDistanceDelta,
    );
    return new Vector2(float(x), float(y));
  }

  static Perpendicular(inDirection: Vector2): Vector2 {
    return new Vector2(float(-inDirection.y), inDirection.x);
  }

  static Reflect(inDirection: Vector2, inNormal: Vector2): Vector2 {
    const [x = 0, y = 0] = reflectOf(
      [inDirection.x, inDirection.y],
      [inNormal.x, inNormal.y],
      () => undocumentedMember("Vector2.Reflect"),
    );
    return new Vector2(float(x), float(y));
  }

  static SignedAngle(from: Vector2, to: Vector2): UdonFloat {
    return signedAngleOf(
      [from.x, from.y],
      [to.x, to.y],
      undefined,
    ) as UdonFloat;
  }

  static readonly zero: Vector2 = new Vector2(float(0), float(0));
  static readonly one: Vector2 = new Vector2(float(1), float(1));
  static readonly up: Vector2 = new Vector2(float(0), float(1));
  static readonly down: Vector2 = new Vector2(float(0), float(-1));
  static readonly left: Vector2 = new Vector2(float(-1), float(0));
  static readonly right: Vector2 = new Vector2(float(1), float(0));
  static readonly positiveInfinity: Vector2 = new Vector2(
    float(Number.POSITIVE_INFINITY),
    float(Number.POSITIVE_INFINITY),
  );
  static readonly negativeInfinity: Vector2 = new Vector2(
    float(Number.NEGATIVE_INFINITY),
    float(Number.NEGATIVE_INFINITY),
  );

  constructor(x: UdonFloat, y: UdonFloat) {
    this.x = Math.fround(x) as UdonFloat;
    this.y = Math.fround(y) as UdonFloat;
  }
}

/**
 * A struct whose members are read-only here: build a new `Bounds` instead of mutating one. The members follow their
 * textbook definition (an axis-aligned box of a center and half-sizes) and promise no result identical to Unity's.
 */
@UdonStub("UnityEngine.Bounds")
export class Bounds {
  // The vectors a getter returns are copies, as the value type's are.
  readonly #center: [number, number, number];
  readonly #extents: [number, number, number];

  constructor(center: Vector3, size: Vector3) {
    this.#center = [
      Math.fround(center.x),
      Math.fround(center.y),
      Math.fround(center.z),
    ];
    this.#extents = [
      mul32(size.x, 0.5),
      mul32(size.y, 0.5),
      mul32(size.z, 0.5),
    ];
  }

  get center(): Vector3 {
    return new Vector3(...(this.#center as [UdonFloat, UdonFloat, UdonFloat]));
  }

  get extents(): Vector3 {
    return new Vector3(...(this.#extents as [UdonFloat, UdonFloat, UdonFloat]));
  }

  get size(): Vector3 {
    return new Vector3(
      ...(this.#extents.map((e) => mul32(e, 2)) as [number, number, number] as [
        UdonFloat,
        UdonFloat,
        UdonFloat,
      ]),
    );
  }

  get min(): Vector3 {
    return new Vector3(...(this.#min() as [UdonFloat, UdonFloat, UdonFloat]));
  }

  get max(): Vector3 {
    return new Vector3(...(this.#max() as [UdonFloat, UdonFloat, UdonFloat]));
  }

  #min(): [number, number, number] {
    return this.#center.map((c, i) => sub32(c, this.#extents[i] as number)) as [
      number,
      number,
      number,
    ];
  }

  #max(): [number, number, number] {
    return this.#center.map((c, i) => add32(c, this.#extents[i] as number)) as [
      number,
      number,
      number,
    ];
  }

  /** Each axis lies between `min` and `max`; a NaN is outside. */
  Contains(point: Vector3): boolean {
    const lo = this.#min();
    const hi = this.#max();
    const p = [
      Math.fround(point.x),
      Math.fround(point.y),
      Math.fround(point.z),
    ];
    return p.every((v, i) => v >= (lo[i] as number) && v <= (hi[i] as number));
  }

  /** The ranges overlap on every axis; touching counts. */
  Intersects(bounds: Bounds): boolean {
    const alo = this.#min();
    const ahi = this.#max();
    const blo = bounds.#min();
    const bhi = bounds.#max();
    return [0, 1, 2].every(
      (i) =>
        (alo[i] as number) <= (bhi[i] as number) &&
        (ahi[i] as number) >= (blo[i] as number),
    );
  }

  /** The squared distance from the point to the nearest point of the box (zero inside), per axis in binary32. */
  SqrDistance(point: Vector3): UdonFloat {
    const closest = this.ClosestPoint(point);
    const axis = (v: number, c: number): number => {
      const d = sub32(Math.fround(v), c);
      return mul32(d, d);
    };
    return add32(
      add32(axis(point.x, closest.x), axis(point.y, closest.y)),
      axis(point.z, closest.z),
    ) as UdonFloat;
  }

  /** Each coordinate clamped to the range from `min` to `max`. */
  ClosestPoint(point: Vector3): Vector3 {
    const lo = this.#min();
    const hi = this.#max();
    const p = [
      Math.fround(point.x),
      Math.fround(point.y),
      Math.fround(point.z),
    ];
    const pick = (i: number): number => {
      const v = p[i] as number;
      return v < (lo[i] as number)
        ? (lo[i] as number)
        : v > (hi[i] as number)
          ? (hi[i] as number)
          : v;
    };
    return new Vector3(float(pick(0)), float(pick(1)), float(pick(2)));
  }
}

// The public Unity Manual page for the component (https://docs.unity3d.com/Manual/class-AudioSource.html) states no default value, so every property of it refuses except `enabled` (true) and `name` (""), which answer without a page behind them.
@UdonStub("UnityEngine.AudioSource")
export class AudioSource extends Component {
  declare rolloffMode: AudioRolloffMode;
  declare velocityUpdateMode: AudioVelocityUpdateMode;
  declare volume: UdonFloat;
  declare pitch: UdonFloat;
  declare loop: boolean;
  declare mute: boolean;
  enabled: boolean = true;
  name: string | null = "";
  declare bypassReverbZones: boolean;
  declare dopplerLevel: UdonFloat;
  declare maxDistance: UdonFloat;
  declare minDistance: UdonFloat;
  declare panStereo: UdonFloat;
  declare playOnAwake: boolean;
  declare priority: UdonInt;
  declare reverbZoneMix: UdonFloat;
  declare spatialBlend: UdonFloat;
  declare spread: UdonFloat;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
  // The Rust compiler rejects isPlaying/Play/Stop/PlayOneShot: what they do depends on clips and the
  // audio device, which a host cannot model. No public page gives a Node-side value, so these refuse like the other members without a default.
  declare readonly isPlaying: boolean;
  Play(): void {
    throw undocumentedMember("AudioSource.Play");
  }
  Stop(): void {
    throw undocumentedMember("AudioSource.Stop");
  }
  PlayOneShot(_clip: AudioClip): void {
    throw undocumentedMember("AudioSource.PlayOneShot");
  }
}

refuseProperties(AudioSource, [
  "rolloffMode",
  "velocityUpdateMode",
  "pitch",
  "loop",
  "mute",
  "bypassReverbZones",
  "playOnAwake",
]);

refuseProperties(AudioSource, [
  "isPlaying",
  "volume",
  "dopplerLevel",
  "panStereo",
  "reverbZoneMix",
  "spatialBlend",
  "spread",
  "priority",
  "minDistance",
  "maxDistance",
]);

@UdonStub("UnityEngine.AudioClip")
export class AudioClip extends UnityObject {}

const UNIT_LENGTH_TOLERANCE = 2 ** -23;

// The public Unity Manual page for the component (https://docs.unity3d.com/Manual/class-Animator.html) states no default value, so every property of it refuses except `enabled` (true), `name` ("") and `humanScale` (1 for a generic rig, which its own page states; `isActiveAndEnabled` is derived; `rootRotation` refuses because its page states only "the rotation of the game object" and no recorded observation covers the rules a model would need).
@UdonStub("UnityEngine.Animator")
export class Animator extends Component {
  static StringToHash(_name: string): UdonInt {
    throw undocumentedMember("Animator.StringToHash");
  }
  declare cullingMode: AnimatorCullingMode;
  declare updateMode: AnimatorUpdateMode;
  enabled: boolean = true;
  name: string | null = "";
  declare applyRootMotion: boolean;
  declare speed: UdonFloat;
  declare keepAnimatorStateOnDisable: boolean;
  declare keepAnimatorControllerStateOnDisable: boolean;
  declare writeDefaultValuesOnDisable: boolean;
  declare layersAffectMassCenter: boolean;
  declare stabilizeFeet: boolean;
  declare feetPivotActive: UdonFloat;
  declare readonly isHuman: boolean;
  declare readonly isInitialized: boolean;
  declare readonly hasRootMotion: boolean;
  declare readonly hasTransformHierarchy: boolean;
  declare readonly isMatchingTarget: boolean;
  declare readonly isOptimizable: boolean;
  get humanScale(): UdonFloat {
    return 1 as UdonFloat;
  }
  declare readonly gravityWeight: UdonFloat;
  declare readonly pivotWeight: UdonFloat;
  declare readonly leftFeetBottomHeight: UdonFloat;
  declare readonly rightFeetBottomHeight: UdonFloat;
  declare readonly layerCount: UdonInt;
  declare readonly parameterCount: UdonInt;
  declare readonly velocity: Vector3;
  declare readonly angularVelocity: Vector3;
  declare readonly deltaPosition: Vector3;
  declare readonly pivotPosition: Vector3;
  declare readonly targetPosition: Vector3;
  declare readonly deltaRotation: Quaternion;
  declare readonly targetRotation: Quaternion;
  declare readonly recorderMode: AnimatorRecorderMode;
  declare rootPosition: Vector3;
  declare rootRotation: Quaternion;
  declare playbackTime: UdonFloat;
  declare recorderStartTime: UdonFloat;
  declare recorderStopTime: UdonFloat;
  get isActiveAndEnabled(): boolean {
    return activeAndEnabled(this);
  }
  SetFloat(_id: UdonInt, _value: UdonFloat): void;
  SetFloat(_name: string, _value: UdonFloat): void;
  SetFloat(_key: UdonInt | string, _value: UdonFloat): void {}
  SetBool(_id: UdonInt, _value: boolean): void;
  SetBool(_name: string, _value: boolean): void;
  SetBool(_key: UdonInt | string, _value: boolean): void {}
  SetInteger(_id: UdonInt, _value: UdonInt): void;
  SetInteger(_name: string, _value: UdonInt): void;
  SetInteger(_key: UdonInt | string, _value: UdonInt): void {}
  SetTrigger(_id: UdonInt): void;
  SetTrigger(_name: string): void;
  SetTrigger(_key: UdonInt | string): void {}
  ResetTrigger(_id: UdonInt): void;
  ResetTrigger(_name: string): void;
  ResetTrigger(_key: UdonInt | string): void {}
  GetBool(_id: UdonInt): boolean;
  GetBool(_name: string): boolean;
  GetBool(_key: UdonInt | string): boolean {
    throw undocumentedMember("Animator.GetBool");
  }
  GetFloat(_id: UdonInt): UdonFloat;
  GetFloat(_name: string): UdonFloat;
  GetFloat(_key: UdonInt | string): UdonFloat {
    throw undocumentedMember("Animator.GetFloat");
  }
  GetInteger(_id: UdonInt): UdonInt;
  GetInteger(_name: string): UdonInt;
  GetInteger(_key: UdonInt | string): UdonInt {
    throw undocumentedMember("Animator.GetInteger");
  }
}

refuseProperties(Animator, [
  "isHuman",
  "isInitialized",
  "hasRootMotion",
  "hasTransformHierarchy",
  "isMatchingTarget",
  "isOptimizable",
  "gravityWeight",
  "pivotWeight",
  "leftFeetBottomHeight",
  "rightFeetBottomHeight",
  "layerCount",
  "parameterCount",
  "velocity",
  "angularVelocity",
  "deltaPosition",
  "pivotPosition",
  "targetPosition",
  "deltaRotation",
  "targetRotation",
  "recorderMode",
  "cullingMode",
  "updateMode",
  "applyRootMotion",
  "writeDefaultValuesOnDisable",
  "layersAffectMassCenter",
  "stabilizeFeet",
  "feetPivotActive",
]);

refuseProperties(Animator, [
  "speed",
  "keepAnimatorStateOnDisable",
  "keepAnimatorControllerStateOnDisable",
  "rootPosition",
  "rootRotation",
  "playbackTime",
  "recorderStartTime",
  "recorderStopTime",
]);
