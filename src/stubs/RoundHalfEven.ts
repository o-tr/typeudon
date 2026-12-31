/** `Mathf.Round`: halves round to the even neighbour, and a negative value that rounds to zero keeps its sign. */
export function roundHalfEven(value: number): number {
  if (!Number.isFinite(value)) {
    return value;
  }
  const floor = Math.floor(value);
  const difference = value - floor;
  let rounded: number;
  if (difference < 0.5) {
    rounded = floor;
  } else if (difference > 0.5) {
    rounded = floor + 1;
  } else {
    rounded = floor % 2 === 0 ? floor : floor + 1;
  }
  return rounded === 0 && (value < 0 || Object.is(value, -0)) ? -0 : rounded;
}
