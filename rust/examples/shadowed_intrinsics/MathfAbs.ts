import {Mathf} from '@ootr/typeudon/stubs/UnityTypes'; import type {UdonFloat} from '@ootr/typeudon/stubs/UdonTypes'; @UdonBehaviour() class MathfAbs extends TypeUdonBehaviour { Start() { const Mathf = { Abs(n: number) { return n; } }; Mathf.Abs(1); } }
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";