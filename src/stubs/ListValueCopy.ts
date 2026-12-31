import { Color, Quaternion, Vector2, Vector3, Vector4 } from "./UnityTypes.js";
import { valueStructCopier } from "./ValueStructCopier.js";

// Bounds keeps its state in private fields and has no mutator, so sharing it is a value copy.
export const copyValue = valueStructCopier([
  Vector2,
  Vector3,
  Vector4,
  Quaternion,
  Color,
]);
