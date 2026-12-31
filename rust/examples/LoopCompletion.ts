import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class LoopCompletion extends TypeUdonBehaviour {
    simple(): number { while (true) { return 7; } }
    count(): number {
        let i = 0;
        for (;;) { i = i + 1; if (i < 3) continue; return i; }
    }
    nested(): number {
        while (true) {
            while (true) { break; }
            switch (1) { case 1: break; default: return -1; }
            return 11;
        }
    }
    cleanup(): number {
        let i = 0;
        while (true) {
            i = i + 1;
            try { if (i < 2) continue; return 13; }
            finally { Debug.Log(i); }
        }
    }
    override(): number {
        let i = 0;
        while (true) {
            try { return 17; }
            finally { if (i === 0) { i = i + 1; continue; } }
        }
    }
    once(): number { do { return 19; } while (false); }
    caught(): number {
        while (true) { try { throw "caught"; } catch { return 23; } }
    }
    Start(): void {
        Debug.Log(this.simple()); Debug.Log(this.count()); Debug.Log(this.nested());
        Debug.Log(this.cleanup()); Debug.Log(this.override()); Debug.Log(this.once());
        Debug.Log(this.caught());
    }
}
