import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
@UdonBehaviour()
class ArrayFields extends TypeUdonBehaviour {
    flags: boolean[] = [];
    words: string[] = ["first", "second"];
    numbers: number[] = [-0, 1.5];
    readonly fixed: boolean[] = [true];

    private Restart() { this.flags = []; }
    private Write() { this.flags[3] = true; }
    private Adopt(values: boolean[]) { this.flags = values; }
    Start() {
        const missing: boolean | undefined = this.flags[0];
        Debug.Log(missing === undefined);
        const old = this.flags;
        this.Write();
        Debug.Log(old.length);
        Debug.Log(old[0] === undefined);
        Debug.Log(old[3] === true);
        this.Restart();
        Debug.Log(old === this.flags);
        Debug.Log(old.length);
        Debug.Log(this.flags.length);

        const replacement = [false, true];
        const alias = replacement;
        this.flags = replacement;
        alias[4] = true;
        Debug.Log(this.flags === alias);
        Debug.Log(this.flags.length);
        Debug.Log(this.flags[0] === false);
        Debug.Log(this.flags[2] === undefined);
        Debug.Log(this.flags[4] === true);

        const supplied = new Array<boolean>(2);
        this.Adopt(supplied);
        supplied[1] = true;
        Debug.Log(this.flags === supplied);
        Debug.Log(this.flags[0] === undefined);
        Debug.Log(this.flags[1] === true);

        this.fixed[2] = false;
        Debug.Log(this.fixed[0] === true);
        Debug.Log(this.fixed[1] === undefined);
        Debug.Log(this.fixed[2] === false);
        this.words[4] = "last";
        Debug.Log(this.words[0]);
        Debug.Log(this.words[3] === undefined);
        Debug.Log(this.words[4]);
        this.numbers[4] = 2.5;
        Debug.Log(this.numbers[0]);
        Debug.Log(this.numbers[1]);
        Debug.Log(this.numbers[3] === undefined);
        Debug.Log(this.numbers[4]);
    }
}
