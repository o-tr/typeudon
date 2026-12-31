import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
class Child { value = 1; constructor() { Debug.Log('effect'); } } class Parent { child = new Child(); Read(): number { return 1; } } @UdonBehaviour() class NestedConstructorEffect extends TypeUdonBehaviour { item = new Parent(); Start() {} }
