import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class PresenceControlFlow extends TypeUdonBehaviour {
    value: number | undefined;
    read(): number | undefined { return this.value; }
    side(): void { this.value = undefined; }
    Start(): void {
        this.value = 31;
        const token = this.read();
        if (token === undefined) return;
        for (let i = 0; i < 2; i++) {
            this.side();
            Debug.Log(token & 15);
            if (i === 0) continue;
            for (let j = 0; j < 2; j++) { Debug.Log(token >>> 4); break; }
        }
        let i = 0;
        while (i < 2) { this.side(); i++; Debug.Log(token & 7); }
        do { Debug.Log(token & 3); i--; } while (i > 0);
        const values = [1, 2];
        for (const value of values) { Debug.Log(token & value); }
        switch (token & 1) {
            case 1: this.side(); Debug.Log(token & 15); break;
            default: Debug.Log("wrong");
        }
        Debug.Log(token);
        Debug.Log(this.value === undefined);
    }
}
