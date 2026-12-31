import { UnmeasuredBehaviorError } from "./VrcJsonParser.js";

/** The runtime name a backend receives; the textbook answers below ignore it. */
export type Target = "mono" | "il2cpp";
export type Lanes = readonly number[];
export type Lanes3 = readonly [number, number, number];
export type Lanes4 = [number, number, number, number];

export type MathfRule =
  | "lerpUnclamped"
  | "lerp"
  | "inverseLerp"
  | "smoothStep"
  | "repeat"
  | "pingPong"
  | "deltaAngle"
  | "lerpAngle"
  | "moveTowardsAngle";

const f = Math.fround;
const DEG = Math.PI / 180;

const clamp = (v: number, lo: number, hi: number): number =>
  v < lo ? lo : v > hi ? hi : v;
const clamp01 = (v: number): number => clamp(v, 0, 1);

// The pages give no formula for these members, so an input on which two textbook shapes could differ (a non-finite argument, a length that is not positive, a negative PingPong time) is refused instead of answered.
const repeat = (t: number, len: number): number =>
  clamp(t - Math.floor(t / len) * len, 0, len);

const deltaAngle = (current: number, target: number): number => {
  const d = repeat(target - current, 360);
  return d > 180 ? d - 360 : d;
};

const moveTowards = (cur: number, to: number, maxDelta: number): number =>
  Math.abs(to - cur) <= maxDelta ? to : cur + Math.sign(to - cur) * maxDelta;

export function mathfRuleOf(
  name: MathfRule,
  _target: Target,
  args: readonly number[],
): number {
  const a = args[0] ?? 0;
  const b = args[1] ?? 0;
  const c = args[2] ?? 0;
  const shaped =
    name === "repeat" ||
    name === "pingPong" ||
    name === "deltaAngle" ||
    name === "lerpAngle" ||
    name === "moveTowardsAngle";
  if (shaped && !args.every(Number.isFinite)) {
    throw new UnmeasuredBehaviorError(
      `Mathf.${name} with a non-finite argument`,
    );
  }
  if ((name === "repeat" || name === "pingPong") && !(b > 0)) {
    throw new UnmeasuredBehaviorError(
      `Mathf.${name} with a length that is not positive`,
    );
  }
  if (name === "pingPong" && a < 0) {
    throw new UnmeasuredBehaviorError(
      "Mathf.pingPong with a negative time, which its page does not show",
    );
  }
  switch (name) {
    case "lerpUnclamped":
      return f(a + (b - a) * c);
    case "lerp":
      return f(a + (b - a) * clamp01(c));
    case "inverseLerp":
      if (a === b) {
        throw new UnmeasuredBehaviorError("Mathf.InverseLerp with a == b");
      }
      return f(clamp01((c - a) / (b - a)));
    case "smoothStep": {
      const t = clamp01(c);
      const h = 3 * t * t - 2 * t * t * t;
      return f(a + (b - a) * h);
    }
    case "repeat":
      return f(repeat(a, b));
    case "pingPong":
      return f(b - Math.abs(repeat(a, 2 * b) - b));
    case "deltaAngle":
      return f(deltaAngle(a, b));
    case "lerpAngle":
      return f(a + deltaAngle(a, b) * clamp01(c));
    case "moveTowardsAngle": {
      const d = deltaAngle(a, b);
      if (Math.abs(d) <= c) return f(b);
      return f(moveTowards(a, a + d, c));
    }
  }
}

type Q = readonly [number, number, number, number];

const qmul = (a: Q, b: Q): [number, number, number, number] => [
  a[3] * b[0] + a[0] * b[3] + a[1] * b[2] - a[2] * b[1],
  a[3] * b[1] - a[0] * b[2] + a[1] * b[3] + a[2] * b[0],
  a[3] * b[2] + a[0] * b[1] - a[1] * b[0] + a[2] * b[3],
  a[3] * b[3] - a[0] * b[0] - a[1] * b[1] - a[2] * b[2],
];

const lane = (v: Lanes, i: number): number => v[i] ?? 0;

const toQ = (v: Lanes): Q => [lane(v, 0), lane(v, 1), lane(v, 2), lane(v, 3)];

export function quaternionEulerOf(x: number, y: number, z: number): Lanes4 {
  // Not refused although its page is silent: the product of the rotations below is NaN for a non-finite angle by the textbook formula itself (sin and cos of a non-finite value are NaN).
  if (!Number.isFinite(x) || !Number.isFinite(y) || !Number.isFinite(z)) {
    return [NaN, NaN, NaN, NaN];
  }
  const hx = x * DEG * 0.5;
  const hy = y * DEG * 0.5;
  const hz = z * DEG * 0.5;
  const qx: Q = [Math.sin(hx), 0, 0, Math.cos(hx)];
  const qy: Q = [0, Math.sin(hy), 0, Math.cos(hy)];
  const qz: Q = [0, 0, Math.sin(hz), Math.cos(hz)];
  const q = qmul(qmul(qy, qx), qz);
  return [f(q[0]), f(q[1]), f(q[2]), f(q[3])];
}

const dot4 = (a: Q, b: Q): number =>
  a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3];

export function quaternionDotOf(a: Lanes, b: Lanes, _target: Target): number {
  return f(dot4(toQ(a), toQ(b)));
}

export function quaternionAngleOf(a: Lanes, b: Lanes, _target: Target): number {
  const qa = toQ(a);
  const qb = toQ(b);
  const norms = Math.sqrt(dot4(qa, qa)) * Math.sqrt(dot4(qb, qb));
  const c = Math.abs(dot4(qa, qb) / norms);
  if (norms === 0 || Number.isNaN(c)) {
    throw new UnmeasuredBehaviorError(
      "Quaternion.Angle of a zero-norm or NaN operand",
    );
  }
  return f(2 * Math.acos(Math.min(c, 1)) * (180 / Math.PI));
}

// https://docs.unity.com/en-us/engine/current/script-reference/unityengine/quaternion.normalize: a quaternion too small to normalize becomes the identity.
const normalized = (q: Q): Q => {
  const n = Math.sqrt(dot4(q, q));
  return n === 0 ? [0, 0, 0, 1] : [q[0] / n, q[1] / n, q[2] / n, q[3] / n];
};

const round4 = (q: Q): Lanes4 => [f(q[0]), f(q[1]), f(q[2]), f(q[3])];

export function quaternionNormalizeOf(q: Lanes, _target: Target): Lanes4 {
  return round4(normalized(toQ(q)));
}

export function quaternionLerpOf(
  a: Lanes,
  b: Lanes,
  t: number,
  clamped: boolean,
  _target: Target,
): Lanes4 {
  const qa = toQ(a);
  const qb = toQ(b);
  const u = clamped ? clamp01(t) : t;
  if (dot4(qa, qb) < 0) {
    throw new UnmeasuredBehaviorError(
      "Quaternion.Lerp of quaternions whose dot product is negative",
    );
  }
  const r: Q = [
    qa[0] + (qb[0] - qa[0]) * u,
    qa[1] + (qb[1] - qa[1]) * u,
    qa[2] + (qb[2] - qa[2]) * u,
    qa[3] + (qb[3] - qa[3]) * u,
  ];
  return round4(normalized(r));
}

export function rotateVectorOf(q: Lanes, v: Lanes, _target: Target): Lanes3 {
  const [ux, uy, uz, w] = toQ(q);
  const [vx, vy, vz] = [lane(v, 0), lane(v, 1), lane(v, 2)];
  const cross = (
    ax: number,
    ay: number,
    az: number,
    bx: number,
    by: number,
    bz: number,
  ) => [ay * bz - az * by, az * bx - ax * bz, ax * by - ay * bx] as const;
  const c1 = cross(ux, uy, uz, vx, vy, vz);
  const c2 = cross(ux, uy, uz, c1[0], c1[1], c1[2]);
  return [
    f(vx + 2 * w * c1[0] + 2 * c2[0]),
    f(vy + 2 * w * c1[1] + 2 * c2[1]),
    f(vz + 2 * w * c1[2] + 2 * c2[2]),
  ];
}

export function colorLerpUnclampedOf(a: Lanes, b: Lanes, t: number): Lanes4 {
  const ch = (i: number): number =>
    f(lane(a, i) + (lane(b, i) - lane(a, i)) * t);
  return [ch(0), ch(1), ch(2), ch(3)];
}

// https://docs.unity.com/en-us/engine/current/script-reference/unityengine/color.grayscale: 0.299 r + 0.587 g + 0.114 b.
export function colorGrayscaleOf(c: Lanes): number {
  return f(0.299 * lane(c, 0) + 0.587 * lane(c, 1) + 0.114 * lane(c, 2));
}
