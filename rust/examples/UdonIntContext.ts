import type { UdonInt as I } from '@ootr/typeudon/stubs/UdonTypes';
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
export class UdonIntContext extends TypeUdonBehaviour {
  Start() {
    const value: I = 3n as I;
    Debug.Log((value + 1n) + 2n); Debug.Log(2n + value);
    Debug.Log(value + -2147483648n); Debug.Log(-1n * value);
    const max: I = 2147483647n as I; Debug.Log(max + 1n);
    Debug.Log(1n << value); Debug.Log(value < 4n);
    switch (value + 1n) { case 3n: Debug.Log('wrong'); break; case 4n: Debug.Log('match'); break; }
  }
}
