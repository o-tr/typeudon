import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";
import { nameof } from "@ootr/typeudon/stubs/UdonTypes";

class Card {
  value = 3;
  get grade(): number { Debug.Log("getter must not run"); return 4; }
}
@UdonBehaviour()
class Nameof extends TypeUdonBehaviour {
  nameof(value: number): string { Debug.Log(value); return 'method'; }
  Make(): Card { Debug.Log("receiver must not run"); return new Card(); }
  Start(): void {
    const 数値 = 10;
    Debug.Log(nameof(数値));
    const card = new Card();
    Debug.Log(nameof(card.value));
    Debug.Log(nameof(card.value).toUpperCase());
    Debug.Log(nameof(card.grade));
    Debug.Log(nameof(this.Make().value));
    Debug.Log(nameof(this.Make));
    Debug.Log(card.value);
    Debug.Log(this.nameof(8));
    { const nameof = 'shadow'; Debug.Log(nameof); }
  }
}
