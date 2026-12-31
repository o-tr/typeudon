import { registerNativeArray } from "./NativeArrayRegistry.js";
import {
  fixedNativeArrayProperties,
  nativeIndexFromProperty,
} from "./NativeCollectionIndex.js";
import type { UdonInt } from "./UdonTypes.js";

const fixedProperties = fixedNativeArrayProperties(TypeError);

/** An owned, fixed-length native array. Ordinary JavaScript arrays are not native arrays. */
export class UdonArray<T, N extends number = number> {
  private declare readonly __element: (value: T) => T;
  declare readonly length: N;
  [index: number]: T;
  private constructor() {}

  /**
   * The Node-side default of an Inspector-filled `@SerializeField` array: the Inspector owns the
   * length and contents in Udon, so the program only reads them. A read at any index throws, as the
   * Udon array faults outside its length.
   */
  static empty<T>(): UdonArray<T> {
    const proxy = new Proxy(
      Object.create(UdonArray.prototype, { length: { value: 0 } }),
      {
        ...fixedProperties,
        get(target, property, receiver) {
          if (nativeIndexFromProperty(property) !== undefined) {
            throw new RangeError("index outside the bounds of the array");
          }
          return Reflect.get(target, property, receiver);
        },
      },
    ) as UdonArray<T>;
    return registerNativeArray(proxy, null);
  }
  static createNumber<N extends number>(_length: N): UdonArray<number, N> {
    throw new Error("UdonArray requires the Udon runtime");
  }
  /** Copy a dense JavaScript number array into independent native storage. */
  static copyNumbers(_source: number[]): UdonArray<number> {
    throw new Error("UdonArray requires the Udon runtime");
  }
  static toNumbers(_source: UdonArray<number>): number[] {
    throw new Error("UdonArray requires the Udon runtime");
  }
  static copyBooleans(_source: boolean[]): UdonArray<boolean> {
    throw new Error("UdonArray requires the Udon runtime");
  }
  static toBooleans(_source: UdonArray<boolean>): boolean[] {
    throw new Error("UdonArray requires the Udon runtime");
  }
  static createBoolean<N extends number>(_length: N): UdonArray<boolean, N> {
    throw new Error("UdonArray requires the Udon runtime");
  }
  static createInt32<N extends number>(_length: N): UdonArray<UdonInt, N> {
    throw new Error("UdonArray requires the Udon runtime");
  }
}
