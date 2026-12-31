import { UdonBehaviour } from '@ootr/typeudon/stubs/UdonDecorators';
import { TypeUdonBehaviour } from '@ootr/typeudon/stubs/TypeUdonBehaviour';
type Group = "low" | "mid" | "high";
interface Rule {
  readonly name: string;
  readonly group: Group;
  weight(open: boolean): number;
}
class Plain implements Rule {
  readonly name = "plain";
  readonly group: Group = "low";
  weight(open: boolean): number { return open ? 1 : 2; }
}
class Fancy implements Rule {
  readonly name = "fancy";
  readonly group: Group = "high";
  weight(open: boolean): number { return open ? 10 : 20; }
}
class Registry {
  private byGroup: Map<Group, Rule[]> = new Map<Group, Rule[]>();
  register(rule: Rule): void {
    const existing = this.byGroup.get(rule.group);
    if (existing === undefined) {
      this.byGroup.set(rule.group, [rule]);
    } else {
      existing.push(rule);
    }
  }
  of(group: Group): Rule[] { return this.byGroup.get(group) ?? []; }
}
class Slots {
  private table: Map<string, (Rule | null)[]> = new Map<string, (Rule | null)[]>();
  put(key: string, items: (Rule | null)[]): void { this.table.set(key, items); }
  at(key: string, index: number): Rule | null { return this.table.get(key)?.[index] ?? null; }
}
@UdonBehaviour()
class MapViewArrays extends TypeUdonBehaviour {
  Start() {
    const registry = new Registry();
    registry.register(new Plain());
    registry.register(new Fancy());
    registry.register(new Plain());
    const low = registry.of("low");
    Debug.Log(low.length);
    Debug.Log(low[1]?.weight(true) ?? -1);
    Debug.Log(registry.of("high")[0]?.name ?? "none");
    Debug.Log(registry.of("mid").length);
    registry.register(new Fancy());
    Debug.Log(registry.of("high").length);
    Debug.Log(registry.of("high")[1]?.weight(false) ?? -1);
    const slots = new Slots();
    const items: (Rule | null)[] = [null, new Fancy()];
    slots.put("k", items);
    Debug.Log(slots.at("k", 0) === null);
    Debug.Log(slots.at("k", 1)?.name ?? "none");
  }
}
