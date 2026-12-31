// Enum values were checked through public APIs.
declare const console: {
  log(...data: unknown[]): void;
  info(...data: unknown[]): void;
  debug(...data: unknown[]): void;
  warn(...data: unknown[]): void;
  error(...data: unknown[]): void;
};

declare class Debug {
  static Log(message: unknown): void;
  static LogWarning(message: unknown): void;
  static LogError(message: unknown): void;
}

declare module "@ootr/typeudon/stubs/UnityTypes" {
  export { VRCInstantiate, VRCPlayerApi, Networking, Utilities } from "@ootr/typeudon/stubs/VRChatTypes";
  import type { UdonDouble, UdonFloat, UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
  import type { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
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
  export class Vector3 {
    constructor(x: UdonFloat, y: UdonFloat, z: UdonFloat);
    readonly x: UdonFloat;
    readonly y: UdonFloat;
    readonly z: UdonFloat;
    Add(other: Vector3): Vector3;
    Subtract(other: Vector3): Vector3;
    Multiply(scalar: UdonFloat): Vector3;
    Dot(other: Vector3): UdonFloat;
    Distance(other: Vector3): UdonFloat;
    readonly magnitude: UdonFloat;
    readonly normalized: Vector3;
    Cross(other: Vector3): Vector3;
    Scale(other: Vector3): Vector3;
    Divide(scalar: UdonFloat): Vector3;
    Lerp(other: Vector3, t: UdonFloat): Vector3;
    readonly sqrMagnitude: UdonFloat;
    static Dot(a: Vector3, b: Vector3): UdonFloat;
    static Distance(a: Vector3, b: Vector3): UdonFloat;
    static Angle(a: Vector3, b: Vector3): UdonFloat;
    static ClampMagnitude(v: Vector3, maxLength: UdonFloat): Vector3;
    static LerpUnclamped(a: Vector3, b: Vector3, t: UdonFloat): Vector3;
    static Max(a: Vector3, b: Vector3): Vector3;
    static Min(a: Vector3, b: Vector3): Vector3;
    static MoveTowards(current: Vector3, target: Vector3, maxDistanceDelta: UdonFloat): Vector3;
    static Project(v: Vector3, onNormal: Vector3): Vector3;
    static ProjectOnPlane(v: Vector3, planeNormal: Vector3): Vector3;
    static Reflect(inDirection: Vector3, inNormal: Vector3): Vector3;
    static SignedAngle(from: Vector3, to: Vector3, axis: Vector3): UdonFloat;
    static Cross(a: Vector3, b: Vector3): Vector3;
    static Scale(a: Vector3, b: Vector3): Vector3;
    static Lerp(a: Vector3, b: Vector3, t: UdonFloat): Vector3;
    static readonly zero: Vector3;
    static readonly one: Vector3;
    static readonly up: Vector3;
    static readonly down: Vector3;
    static readonly left: Vector3;
    static readonly right: Vector3;
    static readonly forward: Vector3;
    static readonly back: Vector3;
    static readonly positiveInfinity: Vector3;
    static readonly negativeInfinity: Vector3;
  }
  export class Vector2 {
    constructor(x: UdonFloat, y: UdonFloat);
    readonly x: UdonFloat;
    readonly y: UdonFloat;
    readonly magnitude: UdonFloat;
    readonly normalized: Vector2;
    Add(other: Vector2): Vector2;
    Subtract(other: Vector2): Vector2;
    Multiply(scalar: UdonFloat): Vector2;
    Dot(other: Vector2): UdonFloat;
    Distance(other: Vector2): UdonFloat;
    Scale(other: Vector2): Vector2;
    Lerp(other: Vector2, t: UdonFloat): Vector2;
    readonly sqrMagnitude: UdonFloat;
    static Dot(a: Vector2, b: Vector2): UdonFloat;
    static Distance(a: Vector2, b: Vector2): UdonFloat;
    static Lerp(a: Vector2, b: Vector2, t: UdonFloat): Vector2;
    static readonly zero: Vector2;
    static readonly one: Vector2;
    static readonly up: Vector2;
    static readonly down: Vector2;
    static readonly left: Vector2;
    static readonly right: Vector2;
    static readonly positiveInfinity: Vector2;
    static readonly negativeInfinity: Vector2;
    static Angle(from: Vector2, to: Vector2): UdonFloat;
    static ClampMagnitude(v: Vector2, maxLength: UdonFloat): Vector2;
    static LerpUnclamped(a: Vector2, b: Vector2, t: UdonFloat): Vector2;
    static Max(a: Vector2, b: Vector2): Vector2;
    static Min(a: Vector2, b: Vector2): Vector2;
    static MoveTowards(current: Vector2, target: Vector2, maxDistanceDelta: UdonFloat): Vector2;
    static Perpendicular(inDirection: Vector2): Vector2;
    static Reflect(inDirection: Vector2, inNormal: Vector2): Vector2;
    static SignedAngle(from: Vector2, to: Vector2): UdonFloat;
  }
  export class Mathf {
    static readonly PI: UdonFloat;
    static readonly Epsilon: UdonFloat;
    static readonly Deg2Rad: UdonFloat;
    static readonly Rad2Deg: UdonFloat;
    static readonly Infinity: UdonFloat;
    static readonly NegativeInfinity: UdonFloat;
    static Pow(value: UdonFloat, exponent: UdonFloat): UdonFloat;
    static GammaToLinearSpace(value: UdonFloat): UdonFloat;
    static LinearToGammaSpace(value: UdonFloat): UdonFloat;
    static PerlinNoise(x: UdonFloat, y: UdonFloat): UdonFloat;
    static PerlinNoise1D(x: UdonFloat): UdonFloat;
    static Clamp(value: UdonFloat, min: UdonFloat, max: UdonFloat): UdonFloat;
    static Clamp(value: UdonInt, min: UdonInt, max: UdonInt): UdonInt;
    static Clamp01(value: UdonFloat): UdonFloat;
    static Lerp(a: UdonFloat, b: UdonFloat, t: UdonFloat): UdonFloat;
    static CeilToInt(value: UdonFloat): UdonInt;
    static FloorToInt(value: UdonFloat): UdonInt;
    static RoundToInt(value: UdonFloat): UdonInt;
    static Abs(value: UdonFloat): UdonFloat;
    static Abs(value: UdonInt): UdonInt;
    static Floor(value: UdonFloat): UdonFloat;
    static Sqrt(value: UdonFloat): UdonFloat;
    static Sin(value: UdonFloat): UdonFloat;
    static Cos(value: UdonFloat): UdonFloat;
    static Tan(value: UdonFloat): UdonFloat;
    static SmoothStep(from: UdonFloat, to: UdonFloat, t: UdonFloat): UdonFloat;
    static MoveTowards(current: UdonFloat, target: UdonFloat, maxDelta: UdonFloat): UdonFloat;
    static InverseLerp(a: UdonFloat, b: UdonFloat, value: UdonFloat): UdonFloat;
    static LerpUnclamped(a: UdonFloat, b: UdonFloat, t: UdonFloat): UdonFloat;
    static Repeat(t: UdonFloat, length: UdonFloat): UdonFloat;
    static PingPong(t: UdonFloat, length: UdonFloat): UdonFloat;
    static DeltaAngle(current: UdonFloat, target: UdonFloat): UdonFloat;
    static LerpAngle(a: UdonFloat, b: UdonFloat, t: UdonFloat): UdonFloat;
    static MoveTowardsAngle(current: UdonFloat, target: UdonFloat, maxDelta: UdonFloat): UdonFloat;
    static IsPowerOfTwo(value: UdonInt): boolean;
    static NextPowerOfTwo(value: UdonInt): UdonInt;
    static ClosestPowerOfTwo(value: UdonInt): UdonInt;
    static Approximately(a: UdonFloat, b: UdonFloat): boolean;
    static Atan2(y: UdonFloat, x: UdonFloat): UdonFloat;
    static Atan(value: UdonFloat): UdonFloat;
    static Asin(value: UdonFloat): UdonFloat;
    static Acos(value: UdonFloat): UdonFloat;
    static Log(value: UdonFloat): UdonFloat;
    static Log(value: UdonFloat, newBase: UdonFloat): UdonFloat;
    static Log10(value: UdonFloat): UdonFloat;
    static Exp(value: UdonFloat): UdonFloat;
    static Sign(value: UdonFloat): UdonFloat;
    static Round(value: UdonFloat): UdonFloat;
    static Min(left: UdonFloat, right: UdonFloat): UdonFloat;
    static Min(left: UdonInt, right: UdonInt): UdonInt;
    static Max(left: UdonFloat, right: UdonFloat): UdonFloat;
    static Max(left: UdonInt, right: UdonInt): UdonInt;
    static Ceil(value: UdonFloat): UdonFloat;
  }
  export class Debug {
    static Log(message: unknown): void;
    static LogWarning(message: unknown): void;
    static LogError(message: unknown): void;
  }
  export class TransformArray {
    readonly Length: UdonInt;
    Get(index: UdonInt): Transform;
  }
  export class MaterialArray {
    readonly Length: UdonInt;
    Get(index: UdonInt): Material | null;
  }
  export class TextMeshProArray {
    readonly Length: UdonInt;
    Get(index: UdonInt): TextMeshPro;
  }
  export class AudioSource extends Component {
    rolloffMode: AudioRolloffMode;
    velocityUpdateMode: AudioVelocityUpdateMode;
    volume: UdonFloat;
    pitch: UdonFloat;
    loop: boolean;
    mute: boolean;
    enabled: boolean;
    name: string | null;
    bypassReverbZones: boolean;
    dopplerLevel: UdonFloat;
    maxDistance: UdonFloat;
    minDistance: UdonFloat;
    panStereo: UdonFloat;
    playOnAwake: boolean;
    priority: UdonInt;
    reverbZoneMix: UdonFloat;
    spatialBlend: UdonFloat;
    spread: UdonFloat;
    readonly isActiveAndEnabled: boolean;
  }
  export class Camera extends Component {
    cameraType: CameraType;
    clearFlags: CameraClearFlags;
    depthTextureMode: DepthTextureMode;
    gateFit: CameraGateFitMode;
    opaqueSortMode: OpaqueSortMode;
    renderingPath: RenderingPath;
    stereoTargetEye: StereoTargetEyeMask;
    transparencySortMode: TransparencySortMode;
    enabled: boolean;
    fieldOfView: UdonFloat;
    nearClipPlane: UdonFloat;
    farClipPlane: UdonFloat;
    orthographic: boolean;
    orthographicSize: UdonFloat;
    name: string | null;
    allowHDR: boolean;
    allowMSAA: boolean;
    backgroundColor: Color;
    depth: UdonFloat;
    cullingMask: UdonInt;
    eventMask: UdonInt;
    useOcclusionCulling: boolean;
    layerCullSpherical: boolean;
    clearStencilAfterLightingPass: boolean;
    forceIntoRenderTexture: boolean;
    useJitteredProjectionMatrixForTransparentRendering: boolean;
    targetDisplay: UdonInt;
    iso: UdonInt;
    bladeCount: UdonInt;
    aperture: UdonFloat;
    focusDistance: UdonFloat;
    shutterSpeed: UdonFloat;
    barrelClipping: UdonFloat;
    anamorphism: UdonFloat;
    stereoConvergence: UdonFloat;
    stereoSeparation: UdonFloat;
    curvature: Vector2;
    transparencySortAxis: Vector3;
    readonly velocity: Vector3;
    readonly isActiveAndEnabled: boolean;
  }
  export class Light extends Component {
    lightShadowCasterMode: LightShadowCasterMode;
    renderMode: LightRenderMode;
    shadowResolution: LightShadowResolution;
    shadows: LightShadows;
    type: LightType;
    enabled: boolean;
    intensity: UdonFloat;
    range: UdonFloat;
    color: Color;
    name: string | null;
    bounceIntensity: UdonFloat;
    colorTemperature: UdonFloat;
    useColorTemperature: boolean;
    cullingMask: UdonInt;
    shadowBias: UdonFloat;
    shadowNormalBias: UdonFloat;
    shadowNearPlane: UdonFloat;
    shadowStrength: UdonFloat;
    spotAngle: UdonFloat;
    cookieSize: UdonFloat;
    shadowCustomResolution: UdonInt;
    useBoundingSphereOverride: boolean;
    useShadowMatrixOverride: boolean;
    useViewFrustumForShadowCasterCull: boolean;
    boundingSphereOverride: Vector4;
    readonly isActiveAndEnabled: boolean;
  }
  export class Rigidbody extends Component {
    collisionDetectionMode: CollisionDetectionMode;
    constraints: RigidbodyConstraints;
    interpolation: RigidbodyInterpolation;
    isKinematic: boolean;
    useGravity: boolean;
    mass: UdonFloat;
    linearVelocity: Vector3;
    angularVelocity: Vector3;
    linearDamping: UdonFloat;
    angularDamping: UdonFloat;
    detectCollisions: boolean;
    freezeRotation: boolean;
    maxDepenetrationVelocity: UdonFloat;
    solverIterations: UdonInt;
    solverVelocityIterations: UdonInt;
    automaticCenterOfMass: boolean;
    automaticInertiaTensor: boolean;
    maxAngularVelocity: UdonFloat;
    maxLinearVelocity: UdonFloat;
    name: string | null;
    AddForce(force: Vector3): void;
    AddForce(force: Vector3, mode: ForceMode): void;
  }
  export class Collider extends Component {
    enabled: boolean;
    isTrigger: boolean;
    providesContacts: boolean;
    hasModifiableContacts: boolean;
    layerOverridePriority: UdonInt;
    name: string | null;
  }
  export class Material extends UnityObject {
    color: Color;
    name: string | null;
    renderQueue: UdonInt;
    enableInstancing: boolean;
    doubleSidedGI: boolean;
    mainTextureOffset: Vector2;
    mainTextureScale: Vector2;
    SetColor(name: string, value: Color): void;
    GetColor(name: string): Color;
    SetFloat(name: string, value: UdonFloat): void;
    SetTextureOffset(name: string, value: Vector2): void;
    SetTextureScale(name: string, value: Vector2): void;
  }
  export class MaterialPropertyBlock {
    constructor();
    readonly isEmpty: boolean;
    Clear(): void;
    SetFloat(name: string, value: UdonFloat): void;
    SetInt(name: string, value: UdonInt): void;
    SetInteger(name: string, value: UdonInt): void;
    SetColor(name: string, value: Color): void;
    SetVector(name: string, value: Vector4): void;
    GetFloat(name: string): UdonFloat;
    GetInt(name: string): UdonInt;
    GetInteger(name: string): UdonInt;
    GetColor(name: string): Color;
    GetVector(name: string): Vector4;
    HasFloat(name: string): boolean;
    HasInt(name: string): boolean;
    HasInteger(name: string): boolean;
    HasVector(name: string): boolean;
    HasColor(name: string): boolean;
    HasProperty(name: string): boolean;
  }
  export class Renderer extends Component {
    lightProbeUsage: LightProbeUsage;
    motionVectorGenerationMode: MotionVectorGenerationMode;
    reflectionProbeUsage: ReflectionProbeUsage;
    shadowCastingMode: ShadowCastingMode;
    enabled: boolean;
    name: string | null;
    allowOcclusionWhenDynamic: boolean;
    forceRenderingOff: boolean;
    receiveShadows: boolean;
    sortingOrder: UdonInt;
    rendererPriority: UdonInt;
    staticShadowCaster: boolean;
    material: Material | null;
    readonly materials: MaterialArray;
    SetPropertyBlock(properties: MaterialPropertyBlock | null): void;
    GetPropertyBlock(properties: MaterialPropertyBlock): void;
    HasPropertyBlock(): boolean;
  }
  export class Animator extends Component {
    static StringToHash(name: string): UdonInt;
    cullingMode: AnimatorCullingMode;
    updateMode: AnimatorUpdateMode;
    enabled: boolean;
    name: string | null;
    applyRootMotion: boolean;
    speed: UdonFloat;
    keepAnimatorStateOnDisable: boolean;
    keepAnimatorControllerStateOnDisable: boolean;
    writeDefaultValuesOnDisable: boolean;
    layersAffectMassCenter: boolean;
    stabilizeFeet: boolean;
    feetPivotActive: UdonFloat;
    readonly isHuman: boolean;
    readonly isInitialized: boolean;
    readonly hasRootMotion: boolean;
    readonly hasTransformHierarchy: boolean;
    readonly isMatchingTarget: boolean;
    readonly isOptimizable: boolean;
    readonly humanScale: UdonFloat;
    readonly gravityWeight: UdonFloat;
    readonly pivotWeight: UdonFloat;
    readonly leftFeetBottomHeight: UdonFloat;
    readonly rightFeetBottomHeight: UdonFloat;
    readonly layerCount: UdonInt;
    readonly parameterCount: UdonInt;
    readonly velocity: Vector3;
    readonly angularVelocity: Vector3;
    readonly deltaPosition: Vector3;
    readonly pivotPosition: Vector3;
    readonly targetPosition: Vector3;
    readonly deltaRotation: Quaternion;
    readonly targetRotation: Quaternion;
    readonly recorderMode: AnimatorRecorderMode;
    rootPosition: Vector3;
    rootRotation: Quaternion;
    playbackTime: UdonFloat;
    recorderStartTime: UdonFloat;
    recorderStopTime: UdonFloat;
    readonly isActiveAndEnabled: boolean;
    GetBool(id: UdonInt): boolean;
    GetBool(name: string): boolean;
    GetFloat(id: UdonInt): UdonFloat;
    GetFloat(name: string): UdonFloat;
    GetInteger(id: UdonInt): UdonInt;
    GetInteger(name: string): UdonInt;
    SetBool(id: UdonInt, value: boolean): void;
    SetBool(name: string, value: boolean): void;
    SetFloat(id: UdonInt, value: UdonFloat): void;
    SetFloat(name: string, value: UdonFloat): void;
    SetInteger(id: UdonInt, value: UdonInt): void;
    SetInteger(name: string, value: UdonInt): void;
    SetTrigger(id: UdonInt): void;
    SetTrigger(name: string): void;
    ResetTrigger(id: UdonInt): void;
    ResetTrigger(name: string): void;
  }
  export class Button extends Component {
    transition: SelectableTransition;
    interactable: boolean;
    enabled: boolean;
    name: string | null;
    readonly isActiveAndEnabled: boolean;
  }
  export class Toggle extends Component {
    transition: SelectableTransition;
    isOn: boolean;
    interactable: boolean;
    enabled: boolean;
    name: string | null;
    readonly isActiveAndEnabled: boolean;
  }
  export class Slider extends Component {
    direction: SliderDirection;
    transition: SelectableTransition;
    value: UdonFloat;
    minValue: UdonFloat;
    maxValue: UdonFloat;
    interactable: boolean;
    normalizedValue: UdonFloat;
    wholeNumbers: boolean;
    enabled: boolean;
    name: string | null;
    readonly isActiveAndEnabled: boolean;
  }
  export class Image extends Component {
    fillMethod: ImageFillMethod;
    type: ImageType;
    color: Color;
    fillAmount: UdonFloat;
    enabled: boolean;
    preserveAspect: boolean;
    fillCenter: boolean;
    fillClockwise: boolean;
    fillOrigin: UdonInt;
    alphaHitTestMinimumThreshold: UdonFloat;
    pixelsPerUnitMultiplier: UdonFloat;
    useSpriteMesh: boolean;
    raycastTarget: boolean;
    maskable: boolean;
    name: string | null;
    readonly depth: UdonInt;
    readonly isActiveAndEnabled: boolean;
  }
  export class InputField extends Component {
    characterValidation: InputFieldCharacterValidation;
    contentType: InputFieldContentType;
    inputType: InputFieldInputType;
    lineType: InputFieldLineType;
    transition: SelectableTransition;
    text: string | null;
    characterLimit: UdonInt;
    readOnly: boolean;
    caretWidth: UdonInt;
    caretBlinkRate: UdonFloat;
    customCaretColor: boolean;
    caretColor: Color;
    selectionColor: Color;
    shouldActivateOnSelect: boolean;
    interactable: boolean;
    enabled: boolean;
    name: string | null;
    readonly multiLine: boolean;
    readonly isFocused: boolean;
    readonly wasCanceled: boolean;
    readonly isActiveAndEnabled: boolean;
  }
  export class UIText extends Component {
    alignment: TextAnchor;
    fontStyle: FontStyle;
    horizontalOverflow: HorizontalWrapMode;
    verticalOverflow: VerticalWrapMode;
    text: string | null;
    color: Color;
    fontSize: UdonInt;
    enabled: boolean;
    lineSpacing: UdonFloat;
    resizeTextForBestFit: boolean;
    resizeTextMinSize: UdonInt;
    resizeTextMaxSize: UdonInt;
    supportRichText: boolean;
    alignByGeometry: boolean;
    raycastTarget: boolean;
    maskable: boolean;
    name: string | null;
    readonly depth: UdonInt;
    readonly isActiveAndEnabled: boolean;
  }
  export class UIDropdown extends Component {
    transition: SelectableTransition;
    value: UdonInt;
    alphaFadeSpeed: UdonFloat;
    interactable: boolean;
    enabled: boolean;
    name: string | null;
    readonly isActiveAndEnabled: boolean;
  }
  export class TMP_Dropdown extends Component {
    value: UdonInt;
    enabled: boolean;
    SetValueWithoutNotify(input: UdonInt): void;
    ClearOptions(): void;
    RefreshShownValue(): void;
    Show(): void;
    Hide(): void;
  }
  // Members: https://docs.unity3d.com/Packages/com.unity.ugui@2.0/api/TMPro.TMP_InputField.html
  export class TMP_InputField extends Component {
    SetTextWithoutNotify(input: string): void;
  }
  export class Scrollbar extends Component {
    direction: ScrollbarDirection;
    transition: SelectableTransition;
    value: UdonFloat;
    size: UdonFloat;
    numberOfSteps: UdonInt;
    interactable: boolean;
    enabled: boolean;
    name: string | null;
    readonly isActiveAndEnabled: boolean;
  }
  export class ScrollRect extends Component {
    horizontalScrollbarVisibility: ScrollRectScrollbarVisibility;
    movementType: ScrollRectMovementType;
    verticalScrollbarVisibility: ScrollRectScrollbarVisibility;
    horizontal: boolean;
    vertical: boolean;
    inertia: boolean;
    elasticity: UdonFloat;
    decelerationRate: UdonFloat;
    scrollSensitivity: UdonFloat;
    horizontalScrollbarSpacing: UdonFloat;
    verticalScrollbarSpacing: UdonFloat;
    velocity: Vector2;
    enabled: boolean;
    name: string | null;
    readonly isActiveAndEnabled: boolean;
  }
  export class ToggleGroup extends Component {
    allowSwitchOff: boolean;
    enabled: boolean;
    name: string | null;
    readonly isActiveAndEnabled: boolean;
  }
  export class Component extends UnityObject {
    readonly gameObject: GameObject;
    readonly transform: Transform;
  }
  export class Canvas extends Component {
    enabled: boolean;
    readonly isActiveAndEnabled: boolean;
    sortingOrder: UdonInt;
    overrideSorting: boolean;
  }
  export class CanvasGroup extends Component {
    enabled: boolean;
    readonly isActiveAndEnabled: boolean;
    alpha: UdonFloat;
    interactable: boolean;
    blocksRaycasts: boolean;
  }
  export class BoxCollider extends Collider {
    size: Vector3;
    center: Vector3;
  }
  export class MeshFilter extends Component {}
  export enum ParticleSystemStopBehavior {
    StopEmittingAndClear = 0,
    StopEmitting = 1,
  }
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
  export class ParticleSystemMainModule {
    duration: UdonFloat;
    loop: boolean;
    prewarm: boolean;
    playOnAwake: boolean;
    maxParticles: UdonInt;
    simulationSpeed: UdonFloat;
    useUnscaledTime: boolean;
    gravityModifierMultiplier: UdonFloat;
    startDelayMultiplier: UdonFloat;
    startLifetimeMultiplier: UdonFloat;
    startSpeedMultiplier: UdonFloat;
    startSizeMultiplier: UdonFloat;
    startSizeXMultiplier: UdonFloat;
    startSizeYMultiplier: UdonFloat;
    startSizeZMultiplier: UdonFloat;
    startRotationMultiplier: UdonFloat;
    startRotationXMultiplier: UdonFloat;
    startRotationYMultiplier: UdonFloat;
    startRotationZMultiplier: UdonFloat;
    flipRotation: UdonFloat;
    startRotation3D: boolean;
    startSize3D: boolean;
    scalingMode: ParticleSystemScalingMode;
    simulationSpace: ParticleSystemSimulationSpace;
    stopAction: ParticleSystemStopAction;
    cullingMode: ParticleSystemCullingMode;
    emitterVelocityMode: ParticleSystemEmitterVelocityMode;
    ringBufferMode: ParticleSystemRingBufferMode;
    gravitySource: ParticleSystemGravitySource;
    emitterVelocity: Vector3;
    ringBufferLoopRange: Vector2;
  }
  export class ParticleSystem extends Component {
    readonly main: ParticleSystemMainModule;
    readonly isPlaying: boolean;
    readonly isPaused: boolean;
    readonly isStopped: boolean;
    readonly isEmitting: boolean;
    readonly particleCount: UdonInt;
    readonly time: UdonFloat;
    Play(): void;
    Play(withChildren: boolean): void;
    Pause(): void;
    Pause(withChildren: boolean): void;
    Stop(): void;
    Stop(withChildren: boolean): void;
    Stop(withChildren: boolean, stopBehavior: ParticleSystemStopBehavior): void;
    Clear(): void;
    Clear(withChildren: boolean): void;
    Emit(count: UdonInt): void;
    IsAlive(): boolean;
    IsAlive(withChildren: boolean): boolean;
  }
  export class MeshRenderer extends Renderer {}
  export class RawImage extends Component {
    enabled: boolean;
    name: string | null;
    raycastTarget: boolean;
    maskable: boolean;
    readonly depth: UdonInt;
    readonly isActiveAndEnabled: boolean;
  }
  export class AudioClip extends UnityObject {}
  export class UnityObject {
    // Declared so that only Unity object subclasses, not any object-shaped value, are assignable.
    private readonly unityObjectBrand: void;
    name: string | null;
    static Destroy(obj: UnityObject): void;
    static Destroy(obj: UnityObject, delay: UdonFloat): void;
  }
  export class GameObject extends UnityObject {
    static Find(name: string): GameObject | null;
    name: string | null;
    layer: UdonInt;
    readonly activeInHierarchy: boolean;
    isStatic: boolean;
    readonly transform: Transform;
    GetComponent(type: typeof Transform): Transform | null;
    GetComponent(type: typeof TextMeshPro): TextMeshPro | null;
    GetComponent(type: typeof TextMeshProUGUI): TextMeshProUGUI | null;
    GetComponent(type: typeof Renderer): Renderer | null;
    GetComponent<T extends Transform>(): Transform | null;
    GetComponent<T extends TextMeshPro>(): TextMeshPro | null;
    GetComponent<T extends TextMeshProUGUI>(): TextMeshProUGUI | null;
    GetComponent<T extends Renderer>(): Renderer | null;
    GetComponent<T extends TypeUdonBehaviour>(): T | null;
    GetComponents(type: typeof Transform): TransformArray;
    GetComponents(type: typeof TextMeshPro): TextMeshProArray;
    GetComponents<T extends Transform>(): TransformArray;
    GetComponents<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInChildren(type: typeof Transform): TransformArray;
    GetComponentsInChildren(type: typeof TextMeshPro): TextMeshProArray;
    GetComponentsInChildren<T extends Transform>(): TransformArray;
    GetComponentsInChildren<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInChildren<T extends Transform>(includeInactive: boolean): TransformArray;
    GetComponentsInChildren<T extends TextMeshPro>(includeInactive: boolean): TextMeshProArray;
    GetComponentsInChildren(type: typeof Transform, includeInactive: boolean): TransformArray;
    GetComponentsInChildren(type: typeof TextMeshPro, includeInactive: boolean): TextMeshProArray;
    GetComponentsInParent(type: typeof Transform): TransformArray;
    GetComponentsInParent(type: typeof TextMeshPro): TextMeshProArray;
    GetComponentsInParent<T extends Transform>(): TransformArray;
    GetComponentsInParent<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInParent<T extends Transform>(includeInactive: boolean): TransformArray;
    GetComponentsInParent<T extends TextMeshPro>(includeInactive: boolean): TextMeshProArray;
    GetComponentsInParent(type: typeof Transform, includeInactive: boolean): TransformArray;
    GetComponentsInParent(type: typeof TextMeshPro, includeInactive: boolean): TextMeshProArray;
    readonly activeSelf: boolean;
    SetActive(value: boolean): void;
  }
  export class Random {
    static InitState(seed: UdonInt): void;
    static readonly value: UdonFloat;
    static Range(minInclusive: UdonInt, maxExclusive: UdonInt): UdonInt;
    static Range(minInclusive: UdonFloat, maxInclusive: UdonFloat): UdonFloat;
    static readonly insideUnitCircle: Vector2;
    static readonly insideUnitSphere: Vector3;
    static readonly onUnitSphere: Vector3;
    static readonly rotation: Quaternion;
    static readonly rotationUniform: Quaternion;
  }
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
  export class Bounds {
    constructor(center: Vector3, size: Vector3);
    readonly center: Vector3;
    readonly size: Vector3;
    readonly extents: Vector3;
    readonly min: Vector3;
    readonly max: Vector3;
    Contains(point: Vector3): boolean;
    Intersects(bounds: Bounds): boolean;
    SqrDistance(point: Vector3): UdonFloat;
    ClosestPoint(point: Vector3): Vector3;
  }
  export class Color {
    constructor(r: UdonFloat, g: UdonFloat, b: UdonFloat, a: UdonFloat);
    constructor(r: UdonFloat, g: UdonFloat, b: UdonFloat);
    readonly r: UdonFloat;
    readonly g: UdonFloat;
    readonly b: UdonFloat;
    readonly a: UdonFloat;
    Equals(other: Color): boolean;
    static Lerp(a: Color, b: Color, t: UdonFloat): Color;
    static LerpUnclamped(a: Color, b: Color, t: UdonFloat): Color;
    static HSVToRGB(h: UdonFloat, s: UdonFloat, v: UdonFloat): Color;
    static HSVToRGB(h: UdonFloat, s: UdonFloat, v: UdonFloat, hdr: boolean): Color;
    readonly grayscale: UdonFloat;
    readonly gamma: Color;
    readonly linear: Color;
    readonly maxColorComponent: UdonFloat;
    static readonly white: Color;
    static readonly black: Color;
    static readonly red: Color;
    static readonly green: Color;
    static readonly blue: Color;
    static readonly yellow: Color;
    static readonly cyan: Color;
    static readonly magenta: Color;
    static readonly gray: Color;
    static readonly grey: Color;
    static readonly clear: Color;
    Add(other: Color): Color;
    Subtract(other: Color): Color;
    Multiply(other: Color): Color;
    Multiply(scalar: UdonFloat): Color;
    Divide(scalar: UdonFloat): Color;
  }
  export class Vector4 {
    constructor(x: UdonFloat, y: UdonFloat, z: UdonFloat, w: UdonFloat);
    readonly x: UdonFloat;
    readonly y: UdonFloat;
    readonly z: UdonFloat;
    readonly w: UdonFloat;
    Add(other: Vector4): Vector4;
    Subtract(other: Vector4): Vector4;
    Multiply(scalar: UdonFloat): Vector4;
    Divide(scalar: UdonFloat): Vector4;
    readonly magnitude: UdonFloat;
    readonly normalized: Vector4;
    readonly sqrMagnitude: UdonFloat;
    static Dot(a: Vector4, b: Vector4): UdonFloat;
    static Scale(a: Vector4, b: Vector4): Vector4;
    static Distance(a: Vector4, b: Vector4): UdonFloat;
    static Lerp(a: Vector4, b: Vector4, t: UdonFloat): Vector4;
    static LerpUnclamped(a: Vector4, b: Vector4, t: UdonFloat): Vector4;
    static Max(a: Vector4, b: Vector4): Vector4;
    static Min(a: Vector4, b: Vector4): Vector4;
    static MoveTowards(current: Vector4, target: Vector4, maxDistanceDelta: UdonFloat): Vector4;
    static readonly zero: Vector4;
    static readonly one: Vector4;
    static readonly positiveInfinity: Vector4;
    static readonly negativeInfinity: Vector4;
  }
  export class Quaternion {
    constructor(x: UdonFloat, y: UdonFloat, z: UdonFloat, w: UdonFloat);
    readonly x: UdonFloat;
    readonly y: UdonFloat;
    readonly z: UdonFloat;
    readonly w: UdonFloat;
    readonly eulerAngles: Vector3;
    Multiply(other: Quaternion): Quaternion;
    Multiply(vector: Vector3): Vector3;
    Equals(other: Quaternion): boolean;
    static readonly identity: Quaternion;
    static Euler(x: UdonFloat, y: UdonFloat, z: UdonFloat): Quaternion;
    static Euler(euler: Vector3): Quaternion;
    static Inverse(rotation: Quaternion): Quaternion;
    static Dot(a: Quaternion, b: Quaternion): UdonFloat;
    static Lerp(a: Quaternion, b: Quaternion, t: UdonFloat): Quaternion;
    static Slerp(a: Quaternion, b: Quaternion, t: UdonFloat): Quaternion;
    static LerpUnclamped(a: Quaternion, b: Quaternion, t: UdonFloat): Quaternion;
    static SlerpUnclamped(a: Quaternion, b: Quaternion, t: UdonFloat): Quaternion;
    static Normalize(q: Quaternion): Quaternion;
    static FromToRotation(fromDirection: Vector3, toDirection: Vector3): Quaternion;
    static Angle(a: Quaternion, b: Quaternion): UdonFloat;
    static AngleAxis(angle: UdonFloat, axis: Vector3): Quaternion;
    static RotateTowards(from: Quaternion, to: Quaternion, maxDegreesDelta: UdonFloat): Quaternion;
    readonly normalized: Quaternion;
    static LookRotation(forward: Vector3): Quaternion;
    static LookRotation(forward: Vector3, upwards: Vector3): Quaternion;
  }
  export class TextMeshProUGUI extends Component {
    text: string | null;
    enabled: boolean;
    color: Color;
    GetComponent(type: typeof Transform): Transform | null;
    GetComponent(type: typeof TextMeshPro): TextMeshPro | null;
    GetComponent(type: typeof TextMeshProUGUI): TextMeshProUGUI | null;
    GetComponent(type: typeof Renderer): Renderer | null;
    GetComponent<T extends Transform>(): Transform | null;
    GetComponent<T extends TextMeshPro>(): TextMeshPro | null;
    GetComponent<T extends TextMeshProUGUI>(): TextMeshProUGUI | null;
    GetComponent<T extends Renderer>(): Renderer | null;
  }
  export class TextMeshPro extends Component {
    text: string | null;
    enabled: boolean;
    color: Color;
    GetComponent(type: typeof Transform): Transform | null;
    GetComponent(type: typeof TextMeshPro): TextMeshPro | null;
    GetComponent(type: typeof TextMeshProUGUI): TextMeshProUGUI | null;
    GetComponent(type: typeof Renderer): Renderer | null;
    GetComponent<T extends Transform>(): Transform | null;
    GetComponent<T extends TextMeshPro>(): TextMeshPro | null;
    GetComponent<T extends TextMeshProUGUI>(): TextMeshProUGUI | null;
    GetComponent<T extends Renderer>(): Renderer | null;
    GetComponents(type: typeof Transform): TransformArray;
    GetComponents(type: typeof TextMeshPro): TextMeshProArray;
    GetComponents<T extends Transform>(): TransformArray;
    GetComponents<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInChildren(type: typeof Transform): TransformArray;
    GetComponentsInChildren(type: typeof TextMeshPro): TextMeshProArray;
    GetComponentsInChildren<T extends Transform>(): TransformArray;
    GetComponentsInChildren<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInChildren<T extends Transform>(includeInactive: boolean): TransformArray;
    GetComponentsInChildren<T extends TextMeshPro>(includeInactive: boolean): TextMeshProArray;
    GetComponentsInChildren(type: typeof Transform, includeInactive: boolean): TransformArray;
    GetComponentsInChildren(type: typeof TextMeshPro, includeInactive: boolean): TextMeshProArray;
    GetComponentsInParent(type: typeof Transform): TransformArray;
    GetComponentsInParent(type: typeof TextMeshPro): TextMeshProArray;
    GetComponentsInParent<T extends Transform>(): TransformArray;
    GetComponentsInParent<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInParent<T extends Transform>(includeInactive: boolean): TransformArray;
    GetComponentsInParent<T extends TextMeshPro>(includeInactive: boolean): TextMeshProArray;
    GetComponentsInParent(type: typeof Transform, includeInactive: boolean): TransformArray;
    GetComponentsInParent(type: typeof TextMeshPro, includeInactive: boolean): TextMeshProArray;
  }
  export class Transform extends Component {
    position: Vector3;
    readonly childCount: UdonInt;
    parent: Transform | null;
    name: string | null;
    readonly root: Transform;
    readonly gameObject: GameObject;
    Find(name: string): Transform | null;
    IsChildOf(parent: Transform): boolean;
    SetParent(parent: Transform | null): void;
    SetParent(parent: Transform | null, worldPositionStays: boolean): void;
    rotation: Quaternion;
    localRotation: Quaternion;
    localPosition: Vector3;
    localScale: Vector3;
    DetachChildren(): void;
    Translate(translation: Vector3): void;
    Translate(translation: Vector3, relativeTo: Space): void;
    Translate(x: UdonFloat, y: UdonFloat, z: UdonFloat): void;
    // The axis forms come first: a `Space` is not an `UdonFloat`, but an `UdonFloat` converts to a `Space`.
    Rotate(axis: Vector3, angle: UdonFloat): void;
    Rotate(axis: Vector3, angle: UdonFloat, relativeTo: Space): void;
    RotateAround(point: Vector3, axis: Vector3, angle: UdonFloat): void;
    Rotate(eulers: Vector3): void;
    Rotate(eulers: Vector3, relativeTo: Space): void;
    Rotate(xAngle: UdonFloat, yAngle: UdonFloat, zAngle: UdonFloat): void;
    Rotate(xAngle: UdonFloat, yAngle: UdonFloat, zAngle: UdonFloat, relativeTo: Space): void;
    LookAt(target: Transform | null): void;
    LookAt(target: Transform | null, worldUp: Vector3): void;
    LookAt(worldPosition: Vector3): void;
    LookAt(worldPosition: Vector3, worldUp: Vector3): void;
    readonly lossyScale: Vector3;
    hasChanged: boolean;
    TransformPoint(point: Vector3): Vector3;
    InverseTransformPoint(point: Vector3): Vector3;
    TransformDirection(direction: Vector3): Vector3;
    InverseTransformDirection(direction: Vector3): Vector3;
    TransformVector(vector: Vector3): Vector3;
    InverseTransformVector(vector: Vector3): Vector3;
    readonly forward: Vector3;
    readonly right: Vector3;
    readonly up: Vector3;
    GetChild(index: UdonInt): Transform;
    GetSiblingIndex(): UdonInt;
    SetSiblingIndex(index: UdonInt): void;
    SetAsFirstSibling(): void;
    SetAsLastSibling(): void;
    GetComponent(type: typeof Transform): Transform | null;
    GetComponent(type: typeof TextMeshPro): TextMeshPro | null;
    GetComponent(type: typeof TextMeshProUGUI): TextMeshProUGUI | null;
    GetComponent(type: typeof Renderer): Renderer | null;
    GetComponent<T extends Transform>(): Transform | null;
    GetComponent<T extends TextMeshPro>(): TextMeshPro | null;
    GetComponent<T extends TextMeshProUGUI>(): TextMeshProUGUI | null;
    GetComponent<T extends Renderer>(): Renderer | null;
    GetComponents(type: typeof Transform): TransformArray;
    GetComponents(type: typeof TextMeshPro): TextMeshProArray;
    GetComponents<T extends Transform>(): TransformArray;
    GetComponents<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInChildren(type: typeof Transform): TransformArray;
    GetComponentsInChildren(type: typeof TextMeshPro): TextMeshProArray;
    GetComponentsInChildren<T extends Transform>(): TransformArray;
    GetComponentsInChildren<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInChildren<T extends Transform>(includeInactive: boolean): TransformArray;
    GetComponentsInChildren<T extends TextMeshPro>(includeInactive: boolean): TextMeshProArray;
    GetComponentsInChildren(type: typeof Transform, includeInactive: boolean): TransformArray;
    GetComponentsInChildren(type: typeof TextMeshPro, includeInactive: boolean): TextMeshProArray;
    GetComponentsInParent(type: typeof Transform): TransformArray;
    GetComponentsInParent(type: typeof TextMeshPro): TextMeshProArray;
    GetComponentsInParent<T extends Transform>(): TransformArray;
    GetComponentsInParent<T extends TextMeshPro>(): TextMeshProArray;
    GetComponentsInParent<T extends Transform>(includeInactive: boolean): TransformArray;
    GetComponentsInParent<T extends TextMeshPro>(includeInactive: boolean): TextMeshProArray;
    GetComponentsInParent(type: typeof Transform, includeInactive: boolean): TransformArray;
    GetComponentsInParent(type: typeof TextMeshPro, includeInactive: boolean): TextMeshProArray;
  }
  export class RectTransform extends Transform {
    anchoredPosition: Vector2;
    sizeDelta: Vector2;
    anchorMin: Vector2;
    anchorMax: Vector2;
    pivot: Vector2;
    offsetMin: Vector2;
    offsetMax: Vector2;
  }
}

declare module "@ootr/typeudon/stubs/UdonBehaviour" {
  import type { EventTiming, NetworkEventTarget, UdonFloat, UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
  export class UdonBehaviour {
    DisableInteractive: boolean;
    InteractionText: string | null;
    RequestSerialization(): void;
    SendCustomEvent(eventName: string): void;
    /** The type id of a project behaviour, as `Class` exports it. */
    GetProgramVariable(symbolName: "__typeudon_type_id"): string;
    /** The completion kind of the behaviour: 0 when its last entry completed normally. */
    GetProgramVariable(symbolName: "__typeudon_completion_kind"): UdonInt;
    GetProgramVariable(symbolName: "__typeudon_error_name"): string;
    GetProgramVariable(symbolName: "__typeudon_error_message"): string;
    /** Hands the completion kind back to normal once the caller has taken the callee's error. */
    SetProgramVariable(symbolName: "__typeudon_completion_kind", value: UdonInt): void;
    SendCustomNetworkEvent(target: NetworkEventTarget, eventName: string): void;
    SendCustomEventDelayedSeconds(eventName: string, delaySeconds: UdonFloat, eventTiming?: EventTiming): void;
    SendCustomEventDelayedFrames(eventName: string, delayFrames: UdonInt, eventTiming?: EventTiming): void;
  }
}

declare module "@ootr/typeudon/stubs/TypeUdonBehaviour" {
  import type { Collider, GameObject, Transform } from "@ootr/typeudon/stubs/UnityTypes";
  import type { SerializationResult, VRCPlayerApi } from "@ootr/typeudon/stubs/VRChatTypes";
  import type { UdonFloat, UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
  import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonBehaviour";
  export class TypeUdonBehaviour extends UdonBehaviour {
    readonly gameObject: GameObject;
    readonly transform: Transform;
    // The events the host runs by name. A handler is an override of one.
    Start(): void;
    FixedUpdate(): void;
    InputDrop(boolValue: boolean, args: unknown): void;
    InputGrab(boolValue: boolean, args: unknown): void;
    InputJump(boolValue: boolean, args: unknown): void;
    InputLookHorizontal(floatValue: number, args: unknown): void;
    InputLookVertical(floatValue: number, args: unknown): void;
    InputMoveHorizontal(floatValue: number, args: unknown): void;
    InputMoveVertical(floatValue: number, args: unknown): void;
    InputUse(boolValue: boolean, args: unknown): void;
    Interact(): void;
    LateUpdate(): void;
    MidiControlChange(channel: UdonInt, number: UdonInt, value: UdonInt): void;
    MidiNoteOff(channel: UdonInt, number: UdonInt, velocity: UdonInt): void;
    MidiNoteOn(channel: UdonInt, number: UdonInt, velocity: UdonInt): void;
    OnAnimatorIK(layerIndex: UdonInt): void;
    OnAnimatorMove(): void;
    OnAudioFilterRead(data: UdonFloat[], channels: UdonInt): void;
    OnAvatarChanged(player: VRCPlayerApi): void;
    OnAvatarEyeHeightChanged(player: VRCPlayerApi, prevEyeHeightAsMeters: number): void;
    OnBecameInvisible(): void;
    OnBecameVisible(): void;
    OnCollisionEnter(other: unknown): void;
    OnCollisionEnter2D(other: unknown): void;
    OnCollisionExit(other: unknown): void;
    OnCollisionExit2D(other: unknown): void;
    OnCollisionStay(other: unknown): void;
    OnCollisionStay2D(other: unknown): void;
    OnControllerColliderHit(hit: unknown): void;
    OnControllerColliderHitPlayer(hit: unknown): void;
    OnDeserialization(result: unknown): void;
    OnDestroy(): void;
    OnDisable(): void;
    OnDrop(): void;
    OnEnable(): void;
    OnImageLoadError(IVRCImageDownload: unknown): void;
    OnImageLoadSuccess(IVRCImageDownload: unknown): void;
    OnInputMethodChanged(inputMethod: unknown): void;
    OnJointBreak(breakForce: number): void;
    OnJointBreak2D(brokenJoint: unknown): void;
    OnLanguageChanged(language: string): void;
    OnMasterTransferred(newMaster: VRCPlayerApi): void;
    OnMouseDown(): void;
    OnMouseDrag(): void;
    OnMouseEnter(): void;
    OnMouseExit(): void;
    OnMouseOver(): void;
    OnMouseUp(): void;
    OnMouseUpAsButton(): void;
    OnOwnershipRequest(requester: VRCPlayerApi, newOwner: VRCPlayerApi): boolean;
    OnOwnershipTransferred(player: VRCPlayerApi): void;
    OnParticleCollision(other: GameObject): void;
    OnParticleTrigger(): void;
    OnPickup(): void;
    OnPickupUseDown(): void;
    OnPickupUseUp(): void;
    OnPersistenceUsageUpdated(): void;
    OnPlayerCollisionEnter(player: VRCPlayerApi): void;
    OnPlayerCollisionExit(player: VRCPlayerApi): void;
    OnPlayerCollisionStay(player: VRCPlayerApi): void;
    OnPlayerDataStorageExceeded(player: VRCPlayerApi): void;
    OnPlayerDataStorageWarning(player: VRCPlayerApi): void;
    OnPlayerJoined(player: VRCPlayerApi): void;
    OnPlayerLeft(player: VRCPlayerApi): void;
    OnPlayerObjectStorageExceeded(player: VRCPlayerApi): void;
    OnPlayerObjectStorageWarning(player: VRCPlayerApi): void;
    OnPlayerParticleCollision(player: VRCPlayerApi): void;
    OnPlayerRespawn(player: VRCPlayerApi): void;
    OnPlayerRestored(player: VRCPlayerApi): void;
    OnPlayerSuspendChanged(player: VRCPlayerApi): void;
    OnPlayerTriggerEnter(player: VRCPlayerApi): void;
    OnPlayerTriggerExit(player: VRCPlayerApi): void;
    OnPlayerTriggerStay(player: VRCPlayerApi): void;
    OnPostRender(): void;
    OnPostSerialization(result: SerializationResult): void;
    OnPreCull(): void;
    OnPreRender(): void;
    OnPreSerialization(): void;
    OnRenderImage(src: unknown, dest: unknown): void;
    OnRenderObject(): void;
    OnScreenUpdate(data: unknown): void;
    OnSpawn(): void;
    OnStationEntered(player: VRCPlayerApi): void;
    OnStationExited(player: VRCPlayerApi): void;
    OnStringLoadError(IVRCStringDownload: unknown): void;
    OnStringLoadSuccess(IVRCStringDownload: unknown): void;
    OnTransformChildrenChanged(): void;
    OnTransformParentChanged(): void;
    OnTriggerEnter(other: Collider): void;
    OnTriggerEnter2D(other: unknown): void;
    OnTriggerExit(other: Collider): void;
    OnTriggerExit2D(other: unknown): void;
    OnTriggerStay(other: Collider): void;
    OnTriggerStay2D(other: unknown): void;
    OnVRCCameraSettingsChanged(camera: unknown): void;
    OnVRCPlusMassGift(gifter: VRCPlayerApi, numGifts: UdonInt): void;
    OnVRCQualitySettingsChanged(): void;
    OnVideoEnd(): void;
    OnVideoError(videoError: unknown): void;
    OnVideoLoop(): void;
    OnVideoPause(): void;
    OnVideoPlay(): void;
    OnVideoReady(): void;
    OnVideoStart(): void;
    OnWillRenderObject(): void;
    PostLateUpdate(): void;
    Update(): void;
    protected static VRCInstantiate(original: GameObject): GameObject;
  }
}

declare module "@ootr/typeudon/stubs/UdonDecorators" {
  export function UdonBehaviour(options?: { syncMode?: "None" | "Continuous" | "Manual"; namespace?: string }): ClassDecorator;
  export function UdonStatic<TFunction extends Function>(target: TFunction): void;
  export function SerializeField(target: object, propertyKey: string | symbol): void;
  export function SubBehaviour(target: object, propertyKey: string | symbol): void;
  export function Owner(target: object, propertyKey: string | symbol): void;
  export function UdonSynced(mode?: "None" | "Linear" | "Smooth"): (target: object, propertyKey: string | symbol) => void;
}

declare module "@ootr/typeudon/stubs/UdonTypes" {
  // Compile-time intrinsic: the call is the spelling of the name its argument ends in.
  export function nameof(value: unknown): string;
  export enum EventTiming {
    Update = 0,
    LateUpdate = 1,
    PostLateUpdate = 2,
    FixedUpdate = 3,
  }
  export enum NetworkEventTarget {
    All = 0,
    Owner = 1,
    Others = 2,
    Self = 3,
  }
  export type UdonFloat = number & { readonly __brand: "UdonFloat" };
  export type UdonDouble = number & { readonly __brand: "UdonDouble" };
  export type UdonByte = number & { readonly __brand: "UdonByte" };
  export type UdonInt = bigint & { readonly __brand: "UdonInt" };
  export type UdonULong = bigint & { readonly __brand: "UdonULong" };
  export type UdonUInt = bigint & { readonly __brand: "UdonUInt" };
  export type UdonLong = bigint & { readonly __brand: "UdonLong" };
  export class UdonTypeConverters {
    static toUdonFloat(value: number): UdonFloat;
    static toUdonInt(value: number | bigint): UdonInt;
    static truncToUdonInt(value: number): UdonInt;
    static toUdonByte(value: number): UdonByte;
    static toUdonUInt(value: number | bigint): UdonUInt;
    static toUdonDouble(value: number): UdonDouble;
    static toUdonLong(value: bigint): UdonLong;
    static toUdonULong(value: bigint): UdonULong;
    static numberToUdonLong(value: number): UdonLong;
    static numberToUdonULong(value: number): UdonULong;
  }
}


declare module "@ootr/typeudon/stubs/DataContainerTypes" {
  import type { UdonInt, UdonLong, UdonFloat, UdonDouble } from "@ootr/typeudon/stubs/UdonTypes";
  // Names: `Reference` is on the data-dictionaries page; `Error` follows from the data-tokens page's "Data Errors" type and `DataToken.Error` property.
  export enum TokenType {
    Null = 0,
    Boolean = 1,
    SByte = 2,
    Byte = 3,
    Short = 4,
    UShort = 5,
    Int = 6,
    UInt = 7,
    Long = 8,
    ULong = 9,
    Float = 10,
    Double = 11,
    String = 12,
    DataList = 13,
    DataDictionary = 14,
    Reference = 15,
    Error = 16,
  }
  export enum DataError {
    None = 0,
    KeyDoesNotExist = 1,
    TypeMismatch = 2,
    TypeUnsupported = 3,
    ValueUnsupported = 4,
    UnableToParse = 5,
    IndexOutOfRange = 6,
  }
  // A getter of the wrong kind halts the VM (recorded in the Unity Editor), so a token is a union
  // by `TokenType` and each arm has only the getters that kind answers. An unproven read is then a
  // type error, and the narrowing that already answers every other union answers this one. A Null
  // token answers `String`, `DataList` and `DataDictionary` with null, an Error token only `String`;
  // `Error` answers its measured code on every token, and DataError.None on a non-error token;
  // the numeric kinds widen Int -> Long -> Float -> Double; no getter is recorded for the others.
  export class DataTokenMembers<K extends TokenType> {
    readonly TokenType: K;
    readonly Error: DataError;
    readonly IsNull: K extends TokenType.Null ? true : false;
    readonly IsNumber: K extends TokenType.Int | TokenType.Long | TokenType.Float | TokenType.Double ? true : false;
    readonly Double: UdonDouble;
    readonly String: string | null;
    readonly Boolean: boolean;
    readonly Int: UdonInt;
    readonly Long: UdonLong;
    readonly Float: UdonFloat;
    readonly DataDictionary: DataDictionary | null;
    readonly DataList: DataList | null;
  }
  type DataTokenArm<K extends TokenType, G extends keyof DataTokenMembers<K>> = Pick<DataTokenMembers<K>, "TokenType" | "Error" | "IsNull" | "IsNumber" | G>;
  export type NullDataToken = DataTokenArm<TokenType.Null, "String" | "DataList" | "DataDictionary">;
  export type ErrorDataToken = DataTokenArm<TokenType.Error, "String">;
  export type BooleanDataToken = DataTokenArm<TokenType.Boolean, "Boolean">;
  export type IntDataToken = DataTokenArm<TokenType.Int, "Int" | "Long" | "Float" | "Double">;
  export type LongDataToken = DataTokenArm<TokenType.Long, "Long" | "Float" | "Double">;
  export type FloatDataToken = DataTokenArm<TokenType.Float, "Float" | "Double">;
  export type DoubleDataToken = DataTokenArm<TokenType.Double, "Double">;
  export type StringDataToken = DataTokenArm<TokenType.String, "String">;
  export type ListDataToken = DataTokenArm<TokenType.DataList, "DataList">;
  export type DictionaryDataToken = DataTokenArm<TokenType.DataDictionary, "DataDictionary">;
  export type OtherDataToken = DataTokenArm<TokenType.SByte | TokenType.Byte | TokenType.Short | TokenType.UShort | TokenType.UInt | TokenType.ULong | TokenType.Reference, never>;
  export type DataToken = NullDataToken | ErrorDataToken | BooleanDataToken | IntDataToken | LongDataToken | FloatDataToken | DoubleDataToken | StringDataToken | ListDataToken | DictionaryDataToken | OtherDataToken;
  interface DataTokenConstructor {
    // The branded numeric types come first: each is also assignable to `number`, which selects
    // the Double overload.
    new (value: UdonInt): IntDataToken;
    new (value: UdonLong): LongDataToken;
    new (value: UdonFloat): FloatDataToken;
    // The selected enum ABI is distinct from Double, even when their JavaScript values coincide.
    new (value: DataError): ErrorDataToken;
    new (value: number): DoubleDataToken;
    new (value: string): StringDataToken;
    new (value: boolean): BooleanDataToken;
    new (value: DataDictionary): DictionaryDataToken;
    new (value: DataList): ListDataToken;
    // A Null token: `new DataToken()` gives TokenType.Null (black-box observation).
    new (): NullDataToken;
  }
  export const DataToken: DataTokenConstructor;
  export class DataList<T = DataToken> {
    [Symbol.iterator](): Iterator<T>;
    constructor();
    readonly Count: UdonInt;
    Add(value: DataToken): void;
    get_Item(index: UdonInt): DataToken;
    set_Item(index: UdonInt, value: DataToken): void;
    Remove(value: DataToken): boolean;
    Insert(index: UdonInt, value: DataToken): void;
    RemoveAt(index: UdonInt): void;
    Clear(): void;
    Sort(): void;
    IndexOf(value: DataToken): UdonInt;
    GetRange(index: UdonInt, count: UdonInt): DataList;
  }
  export class DataDictionary {
    [Symbol.iterator](): Iterator<[DataToken, DataToken]>;
    constructor();
    readonly Count: UdonInt;
    SetValue(key: DataToken, value: DataToken): void;
    get_Item(key: DataToken): DataToken;
    ContainsKey(key: DataToken): boolean;
    Remove(key: DataToken): boolean;
    GetKeys(): DataList;
    GetValues(): DataList;
    ShallowClone(): DataDictionary;
    Clear(): void;
  }
  export class VRCJson {
    static TryDeserializeFromJson(json: string): DataToken;
  }

}


declare module "@ootr/typeudon/stubs/SystemTypes" {
  import type { UdonArray } from "@ootr/typeudon/stubs/ArrayTypes";
  import type { UdonByte, UdonInt, UdonUInt, UdonULong, UdonLong, UdonFloat, UdonDouble } from "@ootr/typeudon/stubs/UdonTypes";
  export class StringArray {
    constructor(length: UdonInt);
    readonly Length: UdonInt;
    Get(index: UdonInt): string | null;
    Set(index: UdonInt, value: string | null): void;
  }
  export class Type {
    static GetType(name: string): Type | null;
  }
  export class Int32 {
    static Parse(value: string): UdonInt;
  }
  export class StringBuilder {
    constructor();
    constructor(value: string);
    Append(value: string): StringBuilder;
    Append(value: boolean): StringBuilder;
    Append(value: UdonInt): StringBuilder;
    Append(value: UdonFloat): StringBuilder;
    Append(value: UdonDouble): StringBuilder;
    ToString(): string;
    Clear(): StringBuilder;
    Insert(index: UdonInt, value: string): StringBuilder;
    Remove(startIndex: UdonInt, length: UdonInt): StringBuilder;
    Replace(oldValue: string, newValue: string): StringBuilder;
    length: UdonInt;
  }
  export class SystemArray {
    static CopyNative(source: UdonArray<UdonByte> | null, sourceIndex: UdonLong, destination: UdonArray<UdonByte> | null, destinationIndex: UdonLong, length: UdonLong): void;
    static CopyNative(source: UdonArray<UdonByte> | null, sourceIndex: UdonInt, destination: UdonArray<UdonByte> | null, destinationIndex: UdonInt, length: UdonInt): void;
    static CopyNative(source: Uint8Array, sourceIndex: UdonInt, destination: Uint8Array, destinationIndex: UdonInt, length: UdonInt): void;
    static CopyNative(source: UdonArray<number>, sourceIndex: UdonInt, destination: UdonArray<number>, destinationIndex: UdonInt, length: UdonInt): void;
    static CopyNative(source: UdonArray<boolean>, sourceIndex: UdonInt, destination: UdonArray<boolean>, destinationIndex: UdonInt, length: UdonInt): void;
    static CopyNative(source: UdonArray<UdonInt>, sourceIndex: UdonInt, destination: UdonArray<UdonInt>, destinationIndex: UdonInt, length: UdonInt): void;
    static CopyNative(source: Uint8Array, sourceIndex: UdonLong, destination: Uint8Array, destinationIndex: UdonLong, length: UdonLong): void;
    static CopyNative(source: UdonArray<number>, sourceIndex: UdonLong, destination: UdonArray<number>, destinationIndex: UdonLong, length: UdonLong): void;
    static CopyNative(source: UdonArray<boolean>, sourceIndex: UdonLong, destination: UdonArray<boolean>, destinationIndex: UdonLong, length: UdonLong): void;
    static CopyNative(source: UdonArray<UdonInt>, sourceIndex: UdonLong, destination: UdonArray<UdonInt>, destinationIndex: UdonLong, length: UdonLong): void;
    static Copy(source: number[], destination: number[], length: UdonInt): void;
    static Copy(source: number[], sourceIndex: UdonInt, destination: number[], destinationIndex: UdonInt, length: UdonInt): void;
    static Copy(source: number[], destination: (number | undefined)[], length: UdonInt): void;
    static Copy(source: number[], sourceIndex: UdonInt, destination: (number | undefined)[], destinationIndex: UdonInt, length: UdonInt): void;
    static Copy(source: (number | undefined)[], destination: (number | undefined)[], length: UdonInt): void;
    static Copy(source: (number | undefined)[], sourceIndex: UdonInt, destination: (number | undefined)[], destinationIndex: UdonInt, length: UdonInt): void;
    static Copy(source: UdonArray<number>, destination: UdonArray<number>, length: UdonInt): void;
    static Copy(source: UdonArray<number>, sourceIndex: UdonInt, destination: UdonArray<number>, destinationIndex: UdonInt, length: UdonInt): void;
    static ConstrainedCopy(source: UdonArray<number>, sourceIndex: UdonInt, destination: UdonArray<number>, destinationIndex: UdonInt, length: UdonInt): void;
    static Clear(array: UdonArray<number>, index: UdonInt, length: UdonInt): void;
    static Reverse(array: UdonArray<number>): void;
    static Reverse(array: UdonArray<number>, index: UdonInt, length: UdonInt): void;
    static Copy(source: UdonArray<boolean>, destination: UdonArray<boolean>, length: UdonInt): void;
    static Copy(source: UdonArray<boolean>, sourceIndex: UdonInt, destination: UdonArray<boolean>, destinationIndex: UdonInt, length: UdonInt): void;
    static ConstrainedCopy(source: UdonArray<boolean>, sourceIndex: UdonInt, destination: UdonArray<boolean>, destinationIndex: UdonInt, length: UdonInt): void;
    static Clear(array: UdonArray<boolean>, index: UdonInt, length: UdonInt): void;
    static Reverse(array: UdonArray<boolean>): void;
    static Reverse(array: UdonArray<boolean>, index: UdonInt, length: UdonInt): void;
    static Copy(source: UdonArray<UdonInt>, destination: UdonArray<UdonInt>, length: UdonInt): void;
    static Copy(source: UdonArray<UdonInt>, sourceIndex: UdonInt, destination: UdonArray<UdonInt>, destinationIndex: UdonInt, length: UdonInt): void;
    static ConstrainedCopy(source: UdonArray<UdonInt>, sourceIndex: UdonInt, destination: UdonArray<UdonInt>, destinationIndex: UdonInt, length: UdonInt): void;
    static Clear(array: UdonArray<UdonInt>, index: UdonInt, length: UdonInt): void;
    static Reverse(array: UdonArray<UdonInt>): void;
    static Reverse(array: UdonArray<UdonInt>, index: UdonInt, length: UdonInt): void;

    static Copy(source: Uint8Array, destination: Uint8Array, length: UdonInt): void;
    static Copy(source: Uint8Array, sourceIndex: UdonInt, destination: Uint8Array, destinationIndex: UdonInt, length: UdonInt): void;
    static ConstrainedCopy(source: Uint8Array, sourceIndex: UdonInt, destination: Uint8Array, destinationIndex: UdonInt, length: UdonInt): void;
    static Clear(array: Uint8Array, index: UdonInt, length: UdonInt): void;
    static Reverse(array: Uint8Array): void;
    static Reverse(array: Uint8Array, index: UdonInt, length: UdonInt): void;
  }
  export class SystemMath {
    static MinInt64(left: UdonLong, right: UdonLong): UdonLong;
    static Abs(value: UdonDouble | number): UdonDouble;
    static Truncate(value: UdonDouble | number): UdonDouble;
    static Pow(x: UdonDouble | number, y: UdonDouble | number): UdonDouble;
  }
  export class SystemBitConverter {
    static ToInt32(array: UdonArray<UdonByte> | null, index: UdonInt): UdonInt;
    static ToInt32(array: Uint8Array | null, index: UdonInt): UdonInt;
    static ToUInt32(array: UdonArray<UdonByte> | null, index: UdonInt): UdonUInt;
    static ToUInt32(array: Uint8Array | null, index: UdonInt): UdonUInt;
    static ToUInt64(array: UdonArray<UdonByte> | null, index: UdonInt): UdonULong;
    static ToUInt64(array: Uint8Array | null, index: UdonInt): UdonULong;
  }
  export class SystemStringOps {
    static Length(text: string): UdonInt;
    static Substring(text: string, start: UdonInt, length: UdonInt): string;
    static Replace(text: string, from: string, to: string): string;
    static CharCodeAt(text: string, index: UdonInt): UdonInt;
  }
  export class SystemSingle {
    static Add(left: UdonFloat, right: UdonFloat): UdonFloat;
    static Subtract(left: UdonFloat, right: UdonFloat): UdonFloat;
    static Multiply(left: UdonFloat, right: UdonFloat): UdonFloat;
    static Divide(left: UdonFloat, right: UdonFloat): UdonFloat;
    static LessThan(left: UdonFloat, right: UdonFloat): boolean;
    static LessThanOrEqual(left: UdonFloat, right: UdonFloat): boolean;
    static GreaterThan(left: UdonFloat, right: UdonFloat): boolean;
    static GreaterThanOrEqual(left: UdonFloat, right: UdonFloat): boolean;
  }
  export class SystemInt32Array {
    static Create(length: UdonInt): UdonArray<UdonInt>;
    static Get(array: UdonArray<UdonInt> | null, index: UdonInt): UdonInt;
    static Set(array: UdonArray<UdonInt> | null, index: UdonInt, value: UdonInt): void;
    static Length(array: UdonArray<UdonInt> | null): UdonInt;
  }
  export class SystemBooleanArray {
    static Create(length: UdonInt): UdonArray<boolean>;
    static Get(array: UdonArray<boolean> | null, index: UdonInt): boolean;
    static Set(array: UdonArray<boolean> | null, index: UdonInt, value: boolean): void;
    static Length(array: UdonArray<boolean> | null): UdonInt;
  }
  export class SystemSingleArray {
    static Create(length: UdonInt): UdonArray<UdonFloat>;
    static Get(array: UdonArray<UdonFloat> | null, index: UdonInt): UdonFloat;
    static Set(array: UdonArray<UdonFloat> | null, index: UdonInt, value: UdonFloat): void;
    static Length(array: UdonArray<UdonFloat> | null): UdonInt;
  }
  export class SystemInt64Array {
    static Create(length: UdonInt): UdonArray<UdonLong>;
    static Get(array: UdonArray<UdonLong> | null, index: UdonInt): UdonLong;
    static Set(array: UdonArray<UdonLong> | null, index: UdonInt, value: UdonLong): void;
    static Length(array: UdonArray<UdonLong> | null): UdonInt;
  }
  export class SystemByteArray {
    static CreateNative(length: UdonInt): UdonArray<UdonByte>;
    static Set(array: UdonArray<UdonByte> | null, index: UdonInt, value: UdonByte): void;
    static Get(array: UdonArray<UdonByte> | null, index: UdonInt): UdonByte;
    static Length(array: UdonArray<UdonByte> | null): UdonInt;
    static Create(length: UdonInt): Uint8Array;
    static Set(array: Uint8Array | null, index: UdonInt, value: UdonByte): void;
    static Get(array: Uint8Array | null, index: UdonInt): UdonByte;
    static Length(array: Uint8Array | null): UdonInt;
  }
  export class Convert {
    static ToBoolean(value: UdonByte): boolean;
    static ToBoolean(value: UdonInt): boolean;
    static ToBoolean(value: UdonFloat): boolean;
    static ToBoolean(value: UdonDouble): boolean;
    static ToBoolean(value: UdonLong): boolean;
    static ToBoolean(value: UdonULong): boolean;
    static ToUInt32(value: UdonByte): UdonUInt;
    static ToUInt64(value: UdonByte): UdonULong;
    static ToInt64(value: UdonULong): UdonLong;
    static ToInt64(value: UdonUInt): UdonLong;
    static ToInt64(value: UdonByte): UdonLong;
    static ToInt64(value: UdonInt): UdonLong;
    static ToInt32(value: UdonByte): UdonInt;
    static ToDouble(value: UdonByte): UdonDouble;
    static ToDouble(value: UdonInt): UdonDouble;
    static ToDouble(value: UdonFloat): UdonDouble;
    static ToDouble(value: UdonDouble): UdonDouble;
    static ToDouble(value: UdonLong): UdonDouble;
    static ToDouble(value: UdonULong): UdonDouble;
    static ToInt32(value: UdonInt): UdonInt;
    static ToInt32(value: UdonLong): UdonInt;
    static ToInt32(value: UdonULong): UdonInt;
    static ToInt32(value: UdonFloat): UdonInt;
    static ToInt32(value: UdonDouble): UdonInt;
    static ToSingle(value: UdonByte): UdonFloat;
    static ToSingle(value: UdonLong): UdonFloat;
    static ToSingle(value: UdonULong): UdonFloat;
    static ToSingle(value: UdonInt): UdonFloat;
    static ToSingle(value: UdonFloat): UdonFloat;
    static ToSingle(value: UdonDouble): UdonFloat;
  }
}

declare module "@ootr/typeudon/stubs/ArrayTypes" {
  import type { UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
  export class UdonArray<T, N extends number = number> {
    private readonly __elementInvariant: (value: T) => T;
    private constructor();
    readonly length: N;
    [index: number]: T;
    static createNumber<N extends number>(length: N): UdonArray<number, N>;
    static copyNumbers(source: number[]): UdonArray<number>;
    static toNumbers(source: UdonArray<number>): number[];
    static copyBooleans(source: boolean[]): UdonArray<boolean>;
    static toBooleans(source: UdonArray<boolean>): boolean[];
    static createBoolean<N extends number>(length: N): UdonArray<boolean, N>;
    static createInt32<N extends number>(length: N): UdonArray<UdonInt, N>;
    static empty<T>(): UdonArray<T>;
  }
}

declare module "@ootr/typeudon/stubs/ListTypes" {
  import type { UdonArray } from "@ootr/typeudon/stubs/ArrayTypes";
  import type { UdonByte, UdonDouble, UdonFloat, UdonInt, UdonLong, UdonUInt, UdonULong } from "@ootr/typeudon/stubs/UdonTypes";
  import type { Bounds, Color, Quaternion, Vector2, Vector3, Vector4 } from "@ootr/typeudon/stubs/UnityTypes";

  export type ValueType = number | boolean | UdonByte | UdonInt | UdonUInt | UdonLong | UdonULong | UdonFloat | UdonDouble | Vector2 | Vector3 | Vector4 | Quaternion | Color | Bounds;
  type NotUnion<T, U = T> = [T extends unknown ? ([U] extends [T] ? false : true) : never] extends [false] ? unknown : never;
  type ExactBrand<T, B> = [T] extends [B] ? ([B] extends [T] ? unknown : never) : never;
  type ExactStruct<T, V> = [T] extends [V] ? [V] extends [T] ? NotUnion<T> : never : never;
  type SingleFamily<T> =
    | ExactBrand<T, UdonByte> | ExactBrand<T, UdonInt> | ExactBrand<T, UdonUInt> | ExactBrand<T, UdonLong>
    | ExactBrand<T, UdonULong> | ExactBrand<T, UdonFloat> | ExactBrand<T, UdonDouble>
    | ExactStruct<T, Vector2> | ExactStruct<T, Vector3> | ExactStruct<T, Vector4>
    | ExactStruct<T, Quaternion> | ExactStruct<T, Color> | ExactStruct<T, Bounds>;
  export type DefaultGuard<T> = [T] extends [never] ? never : null extends T ? unknown : [number] extends [T] ? ([T] extends [number] ? unknown : never) : [boolean] extends [T] ? ([T] extends [boolean] ? unknown : never) : SingleFamily<T>;

  export class UdonList<T> implements Iterable<T> {
    private readonly __element: (value: T) => T;
    [index: number]: T;
    constructor(...defaultValue: [] | [T]);
    static withLength<T>(length: number & DefaultGuard<T>, defaultValue: T): UdonList<T>;
    static of<T>(...items: T[]): UdonList<T>;
    static from<T>(source: readonly T[], ...defaultValue: [] | [T]): UdonList<T>;
    static fromNative<T>(source: UdonArray<T> & DefaultGuard<T>, ...defaultValue: [] | [T]): UdonList<T>;
    readonly length: number;
    get(index: number): T;
    set(index: number, value: T): void;
    push(...items: T[]): number;
    pop(): T;
    insert(index: number, value: T): void;
    removeAt(index: number): T;
    clear(): void;
    resize(this: UdonList<T> & DefaultGuard<T>, newLength: number): void;
    truncate(newLength: number): void;
    reserve(capacity: number): void;
    fill(value: T, start?: number, end?: number): this;
    indexOf(value: T, fromIndex?: number): number;
    includes(value: T, fromIndex?: number): boolean;
    slice(start?: number, end?: number): UdonList<T>;
    concat(other: UdonList<T>): UdonList<T>;
    reverse(): this;
    sort(): this;
    forEach(callback: (value: T, index: number, list: UdonList<T>) => void): void;
    map<U>(callback: (value: T, index: number, list: UdonList<T>) => U, ...defaultValue: [] | [U]): UdonList<U>;
    filter(callback: (value: T, index: number, list: UdonList<T>) => boolean): UdonList<T>;
    some(callback: (value: T, index: number, list: UdonList<T>) => boolean): boolean;
    every(callback: (value: T, index: number, list: UdonList<T>) => boolean): boolean;
    reduce(callback: (accumulator: T, value: T, index: number, list: UdonList<T>) => T): T;
    reduce<U>(callback: (accumulator: U, value: T, index: number, list: UdonList<T>) => U, initial: U): U;
    [Symbol.iterator](): Iterator<T>;
    toArray(): T[];
    toNative(): UdonArray<T>;
  }
}

// The published stubs define these in VRChatTypes; UnityTypes keeps re-exporting them so the
// import paths this compiler has accepted keep working.
declare module "@ootr/typeudon/stubs/VRChatTypes" {
  import type { Quaternion, Vector3, GameObject, Component, Transform, ForceMode, Color, Material, SelectableTransition, TMP_Dropdown } from "@ootr/typeudon/stubs/UnityTypes";
  import type { UdonDouble, UdonFloat, UdonInt } from "@ootr/typeudon/stubs/UdonTypes";
  import type { StringArray } from "@ootr/typeudon/stubs/SystemTypes";

  export enum VRCPickupAutoHoldMode {
    AutoDetect = 0,
    Sometimes = 1,
    No = 2,
    Yes = 3,
  }
  export enum VRCPickupOrientation {
    Any = 0,
    Grip = 1,
    Gun = 2,
  }
  export class VRCPickup extends Component {
    enabled: boolean;
    readonly isActiveAndEnabled: boolean;
    pickupable: boolean;
    DisallowTheft: boolean;
    allowManipulationWhenEquipped: boolean;
    proximity: UdonFloat;
    readonly Proximity: UdonFloat;
    ThrowVelocityBoostMinSpeed: UdonFloat;
    ThrowVelocityBoostScale: UdonFloat;
    AutoHold: VRCPickupAutoHoldMode;
    orientation: VRCPickupOrientation;
    MomentumTransferMethod: ForceMode;
    readonly IsHeld: boolean;
    InteractionText: string | null;
    UseText: string | null;
    ExactGrip: Transform | null;
    ExactGun: Transform | null;
  }
  export class VRCStation extends Component {
    enabled: boolean;
    readonly isActiveAndEnabled: boolean;
    canUseStationFromStation: boolean;
    disableStationExit: boolean;
    readonly seated: boolean;
    stationEnterPlayerLocation: Transform | null;
    stationExitPlayerLocation: Transform | null;
  }
  export class VRCObjectSync extends Component {
    enabled: boolean;
    readonly isActiveAndEnabled: boolean;
  }
  export class VRCAvatarPedestal extends Component {
    enabled: boolean;
    readonly isActiveAndEnabled: boolean;
    ChangeAvatarsOnUse: boolean;
    scale: UdonFloat;
    blueprintId: string | null;
    Placement: Transform | null;
  }
  export class VRCPortalMarker extends Component {
    enabled: boolean;
    readonly isActiveAndEnabled: boolean;
    roomId: string | null;
  }
  // AtRest and Offset members beyond the page's own examples (position and rotation constraints, per-source parent offsets) are an inference, as for ScaleAtRest below: the Constraints API page says the properties are "appropriately named"; the names on aim, look-at and parent constraints follow that rule and were not measured (see src/stubs/VRChatTypes.ts).
  export class VRCAimConstraint extends Component {
    enabled: boolean;
    FreezeToWorld: boolean;
    GlobalWeight: UdonFloat;
    IsActive: boolean;
    Locked: boolean;
    RebakeOffsetsWhenUnfrozen: boolean;
    SmoothingFactor: UdonFloat;
    SolveInLocalSpace: boolean;
    AimAxis: Vector3;
    RotationAtRest: Vector3;
    RotationOffset: Vector3;
    UpAxis: Vector3;
    WorldUpTransform: Transform | null;
    WorldUpVector: Vector3;
    readonly TargetTransform: Transform | null;
  }
  export class VRCLookAtConstraint extends Component {
    enabled: boolean;
    FreezeToWorld: boolean;
    GlobalWeight: UdonFloat;
    IsActive: boolean;
    Locked: boolean;
    RebakeOffsetsWhenUnfrozen: boolean;
    SmoothingFactor: UdonFloat;
    SolveInLocalSpace: boolean;
    Roll: UdonFloat;
    RotationAtRest: Vector3;
    RotationOffset: Vector3;
    UseUpTransform: boolean;
    WorldUpTransform: Transform | null;
    readonly TargetTransform: Transform | null;
  }
  export class VRCParentConstraint extends Component {
    enabled: boolean;
    FreezeToWorld: boolean;
    GlobalWeight: UdonFloat;
    IsActive: boolean;
    Locked: boolean;
    RebakeOffsetsWhenUnfrozen: boolean;
    SmoothingFactor: UdonFloat;
    SolveInLocalSpace: boolean;
    PositionAtRest: Vector3;
    RotationAtRest: Vector3;
    readonly TargetTransform: Transform | null;
  }
  export class VRCPositionConstraint extends Component {
    enabled: boolean;
    FreezeToWorld: boolean;
    GlobalWeight: UdonFloat;
    IsActive: boolean;
    Locked: boolean;
    RebakeOffsetsWhenUnfrozen: boolean;
    SmoothingFactor: UdonFloat;
    SolveInLocalSpace: boolean;
    PositionAtRest: Vector3;
    PositionOffset: Vector3;
    readonly TargetTransform: Transform | null;
  }
  export class VRCRotationConstraint extends Component {
    enabled: boolean;
    FreezeToWorld: boolean;
    GlobalWeight: UdonFloat;
    IsActive: boolean;
    Locked: boolean;
    RebakeOffsetsWhenUnfrozen: boolean;
    SmoothingFactor: UdonFloat;
    SolveInLocalSpace: boolean;
    RotationAtRest: Vector3;
    RotationOffset: Vector3;
    readonly TargetTransform: Transform | null;
  }
  export class VRCScaleConstraint extends Component {
    enabled: boolean;
    FreezeToWorld: boolean;
    GlobalWeight: UdonFloat;
    IsActive: boolean;
    Locked: boolean;
    RebakeOffsetsWhenUnfrozen: boolean;
    SmoothingFactor: UdonFloat;
    SolveInLocalSpace: boolean;
    // ScaleAtRest and ScaleOffset are an inference: the Constraints API page names the position and rotation at-rest and offset values and says the properties are "appropriately named"; the scale names follow that rule and were not measured (see src/stubs/VRChatTypes.ts).
    ScaleAtRest: Vector3;
    ScaleOffset: Vector3;
    readonly TargetTransform: Transform | null;
  }
  export class VRCInstantiate {
    static Instantiate(original: GameObject): GameObject;
  }
  export class SerializationResult {
    readonly success: boolean;
    readonly byteCount: UdonInt;
  }
  export class VRCPlayerApiArray {
    constructor(length: UdonInt);
    readonly Length: UdonInt;
    Get(index: UdonInt): VRCPlayerApi | null;
    Set(index: UdonInt, value: VRCPlayerApi | null): void;
  }
  // Members: https://creators.vrchat.com/worlds/udon/persistence/player-data/
  export class PlayerData {
    static HasKey(player: VRCPlayerApi, key: string): boolean;
    static SetInt(key: string, value: UdonInt): void;
    static TryGetInt(player: VRCPlayerApi, key: string): UdonInt | undefined;
  }

  export class VRCPlayerApi {
    static GetPlayerById(id: UdonInt): VRCPlayerApi | null;
    static GetPlayerCount(): UdonInt;
    static GetPlayers(players: VRCPlayerApiArray): VRCPlayerApiArray;
    readonly displayName: string | null;
    readonly playerId: UdonInt;
    readonly isLocal: boolean;
    readonly isMaster: boolean;
    IsOwner(obj: GameObject): boolean;
    IsUserInVR(): boolean;
    GetPosition(): Vector3;
    GetVelocity(): Vector3;
    GetRotation(): Quaternion;
    TeleportTo(position: Vector3, rotation: Quaternion): void;
    SetVelocity(velocity: Vector3): void;
    Immobilize(immobilize: boolean): void;
    EnablePickups(enable: boolean): void;
    UseLegacyLocomotion(): void;
    GetWalkSpeed(): UdonFloat;
    GetRunSpeed(): UdonFloat;
    GetJumpImpulse(): UdonFloat;
    GetStrafeSpeed(): UdonFloat;
    GetGravityStrength(): UdonFloat;
    SetWalkSpeed(speed: UdonFloat): void;
    SetRunSpeed(speed: UdonFloat): void;
    SetStrafeSpeed(speed: UdonFloat): void;
    SetJumpImpulse(impulse: UdonFloat): void;
    SetGravityStrength(strength: UdonFloat): void;
  }
  export class Networking {
    static readonly LocalPlayer: VRCPlayerApi | null;
    static readonly Master: VRCPlayerApi | null;
    static readonly IsMaster: boolean;
    static readonly IsInstanceOwner: boolean;
    static readonly IsClogged: boolean;
    // IsNetworkSettled and the two server-time methods below: https://creators.vrchat.com/worlds/udon/networking/network-components/
    static readonly IsNetworkSettled: boolean;
    static IsOwner(obj: GameObject): boolean;
    static IsOwner(player: VRCPlayerApi, obj: GameObject): boolean;
    static GetOwner(obj: GameObject): VRCPlayerApi | null;
    static SetOwner(player: VRCPlayerApi, obj: GameObject): void;
    static GetServerTimeInMilliseconds(): UdonInt;
    static GetServerTimeInSeconds(): UdonDouble;
    static CalculateServerDeltaTime(timeInSeconds: UdonDouble, previousTimeInSeconds: UdonDouble): UdonDouble;
  }
  export class NetworkCalling {
    static readonly CallingPlayer: VRCPlayerApi | null;
    static readonly InNetworkCall: boolean;
  }
  export class Utilities {
    static IsValid(obj: unknown): obj is {};
  }
}
