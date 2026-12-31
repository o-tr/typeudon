import { UnmeasuredBehaviorError } from "./VrcJsonParser.js";
export type Lanes = readonly number[];

const f = Math.fround;
const lane = (v: Lanes, i: number): number => v[i] ?? 0;
const round = (v: readonly number[]): number[] => v.map(f);

const dot = (a: Lanes, b: Lanes): number =>
  a.reduce((s, x, i) => s + x * lane(b, i), 0);
const norm = (a: Lanes): number => Math.sqrt(dot(a, a));
const sub = (a: Lanes, b: Lanes): number[] => a.map((x, i) => x - lane(b, i));
const cross = (a: Lanes, b: Lanes): number[] => [
  lane(a, 1) * lane(b, 2) - lane(a, 2) * lane(b, 1),
  lane(a, 2) * lane(b, 0) - lane(a, 0) * lane(b, 2),
  lane(a, 0) * lane(b, 1) - lane(a, 1) * lane(b, 0),
];
const direction = (a: Lanes): number[] | undefined => {
  const peak = Math.max(...a.map(Math.abs));
  return peak === 0 ? undefined : a.map((x) => x / peak);
};
// Each vector is divided by its own largest component first, so proportional
// vectors become identical lane for lane and their difference cancels exactly,
// and huge components cannot overflow the norms.
const angle = (a: Lanes, b: Lanes): number => {
  const ua = direction(a);
  const ub = direction(b);
  // The pages state no angle with a zero vector, so it is refused.
  if (ua === undefined || ub === undefined) {
    throw new UnmeasuredBehaviorError("An angle with a zero vector");
  }
  const na = norm(ua);
  const nb = norm(ub);
  const diff = ua.map((x, i) => nb * x - na * (ub[i] ?? 0));
  const sum = ua.map((x, i) => nb * x + na * (ub[i] ?? 0));
  return 2 * Math.atan2(norm(diff), norm(sum)) * (180 / Math.PI);
};
// https://docs.unity.com/en-us/engine/current/script-reference/unityengine/vector3.project: the result is a zero vector when onNormal is almost zero.
// Projection onto a zero vector is undefined; it gives the zero vector, as the zero-length case of normalizing does.
const project = (v: Lanes, n: Lanes): number[] => {
  const nn = dot(n, n);
  if (nn === 0) return n.map(() => 0);
  const k = dot(v, n) / nn;
  return n.map((x) => x * k);
};

export function sqrMagnitudeOf(l: Lanes): number {
  return f(dot(l, l));
}

export function magnitudeOf(l: Lanes): number {
  return f(norm(l));
}

export function normalizedOf(l: Lanes): number[] {
  const m = norm(l);
  return round(m === 0 ? l.map(() => 0) : l.map((x) => x / m));
}

export function dotOf(a: Lanes, b: Lanes, _refuse?: () => Error): number {
  return f(dot(a, b));
}

export function distanceOf(a: Lanes, b: Lanes): number {
  return f(norm(sub(a, b)));
}

export function lerpOf(
  a: Lanes,
  b: Lanes,
  t: number,
  clamped: boolean,
): number[] {
  const ft = f(t);
  const u = clamped ? Math.min(Math.max(ft, 0), 1) : ft;
  if (u === 1) return round(a.map((_, i) => lane(b, i)));
  if (u === 0) return round(a);
  return round(a.map((x, i) => x + (lane(b, i) - x) * u));
}

export function crossOf(a: Lanes, b: Lanes): number[] {
  return round(cross(a, b));
}

export function reflectOf(
  incoming: Lanes,
  normal: Lanes,
  _refuse?: () => Error,
): number[] {
  const k = 2 * dot(incoming, normal);
  return round(incoming.map((x, i) => x - k * lane(normal, i)));
}

export function moveTowardsOf(
  current: Lanes,
  target: Lanes,
  maxDelta: number,
): number[] {
  maxDelta = f(maxDelta);
  const d = sub(target, current);
  const dist = norm(d);
  if (dist === 0 || dist <= maxDelta) return round(target);
  return round(current.map((x, i) => x + ((d[i] ?? 0) / dist) * maxDelta));
}

export function angleOf(a: Lanes, b: Lanes): number {
  return f(angle(a, b));
}

export function clampMagnitudeOf(v: Lanes, maxLength: number): number[] {
  maxLength = f(maxLength);
  const m = norm(v);
  return round(m <= maxLength ? v : v.map((x) => (x / m) * maxLength));
}

export function projectOf(v: Lanes, onNormal: Lanes): number[] {
  return round(project(v, onNormal));
}

export function projectOnPlaneOf(v: Lanes, planeNormal: Lanes): number[] {
  const p = project(v, planeNormal);
  return round(v.map((x, i) => x - (p[i] ?? 0)));
}

export function signedAngleOf(
  a: Lanes,
  b: Lanes,
  axis: Lanes | undefined,
): number {
  const s =
    axis === undefined
      ? lane(a, 0) * lane(b, 1) - lane(a, 1) * lane(b, 0)
      : dot(axis, cross(a, b));
  return f(angle(a, b) * (s < 0 ? -1 : 1));
}
