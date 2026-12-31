import { type UdonInt, UdonTypeConverters } from '@ootr/typeudon/stubs/UdonTypes'; @UdonBehaviour() class UdonConverter extends TypeUdonBehaviour { Start() { const UdonTypeConverters = { toUdonInt(n: number) { return n; } }; UdonTypeConverters.toUdonInt(2); } }
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
