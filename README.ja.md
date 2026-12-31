# TypeUdon

[English](README.md) | [日本語](README.ja.md)

TypeUdon は、TypeScript を自己完結した Udon Assembly（`.tasm`）へコンパイルする Rust 製のコンパイラです。UdonSharp 互換の TypeScript スタブも同梱しています。

> TypeUdon は独立したプロジェクトです。VRChat Inc.、Unity Technologies、UdonSharp プロジェクトとは提携しておらず、これらによる承認や後援も受けていません。VRChat、Udon、UdonSharp、Unity はそれぞれの所有者の名称・商標であり、出力の対象プラットフォームとスタブが模倣する API を示すためにのみ使用しています。TypeUdon は VRChat SDK や Unity の一部を含まず、配布もしません。これらは各自で、それぞれの利用条件に従ってインストールしてください。

## TypeUdon の位置づけ

TypeUdon は UdonSharp の代替ではありません。U# では書きにくい、あるいは安全に保ちにくいコアロジックを TypeScript で書いて TypeUdon でコンパイルし、Unity 層に触れるコードは UdonSharp で書きます。目指すのは、テストしやすく（Node 上でも動作します）、より安全で、書きやすく、U# のコードから単純なインターフェースで使えるロジックです。目標は安全性と実行時の速度であり、Unity 層の extern やコンポーネントの網羅は意図的に目標としていません。表記ごとの意味論（標準的な TypeScript では ECMAScript、`UdonInt` のような Udon スタブに対して書いたコードでは .NET/Unity）でコンパイルできない構文は、診断を出して拒否します（[対応範囲と既知の拒否](#対応範囲と既知の拒否)を参照）。

## 特徴

- Rust 製の TypeScript 型検査と正規化 → 型付き HIR → バックエンド → Udon Assembly（`rust/`）
- 型付き HIR と出力のパイプライン内での任意の最適化
- ディレクトリ単位のバッチ変換
- VRChat/Unity の型に対する UdonSharp 互換スタブ

## インストール

Node.js 24 以上を使用します。ソースからビルドする場合は pnpm 10.15.1 と [Rust のビルド環境](rust/README.md#build-and-run) を用意してください。Linux では [Zig と cargo-zigbuild](#プラットフォームパッケージのビルド) も必要です。リポジトリのルートで次を実行します。

```bash
pnpm install --frozen-lockfile
pnpm build:package
node dist/cli/index.js --help
```

以下の例の `typeudon` は、ローカルビルドでは `node dist/cli/index.js` に置き換えてください。npm で配布されているバージョンを使う場合は、利用するプロジェクトで次を実行します。

```bash
pnpm add @ootr/typeudon
```

## 対応範囲と既知の拒否

TypeUdon はプロジェクト自身の TypeScript をコンパイルし、見えているプログラムがすべてであるものとして扱います。Proxy のトラップ、プロトタイプの変更（`.prototype` への代入を含む）、`eval` と `new Function` はモデル化せず、認識できる形で現れた場合は拒否します。

リリース方針: ある構文は、ECMAScript の定義どおりに振る舞う Udon Assembly にコンパイルされる（Node が基準です）か、診断を出して拒否されるかのどちらかです。拒否は既知の制限であり、不具合ではありません。一方、サポート対象の慣用的なプログラムがコンパイルでき、その結果が ECMAScript の定義（Node が基準。呼び出しスタックの最大深さのようなホスト依存の挙動を除く）と異なる場合は不具合です。上記のチェックをすり抜けるよう意図的に作られた書き方（たとえば間接的な `eval` や特殊なプロトタイプ変更）は設計の対象外で、そこで見つかった差異は既知の問題として記録します。

### 型安全性

コンパイラはプログラムの TypeScript の型が正しいことに依存します。値の持ち方や省略できる検査は型で決まります。そのため、何も確かめていない型を主張できる書き方は拒否し、代わりの書き方を診断で示します。

- プロジェクトのソースに明示した `any` は、型別名、型引数、型アサーションの中でも拒否します。`ReturnType<typeof JSON.parse>` のように型検査の結果が `any` になる型注釈も拒否します。型が分かるときは具体型を指定してください。分からないときは `unknown` と宣言し、使う前に `if (typeof value === "number") { Debug.Log(value + 1); }` のように絞り込んでください。`Generator<number>` では、ジェネレーターの終了時に返す値と `next` に渡す引数の型がライブラリの既定値である `any` になります。このような暗黙の `any` はこの検査の対象外です。
- 非 null アサーション (`x!`) はすべて拒否します。値を変数に取って確かめる (`const item = items[i]; if (item !== undefined) { ... }`)、代わりの値を与える (`items[i] ?? 0`)、または常に値があることを表す型を宣言してください。本当に非 null だと証明できる `!` は原則としては許容できますが、証明のコストに見合わないため実装していません。
- 型アサーション (`x as T`、`<T>x`) は、その位置の `x` の型だけで `T` だと分かる場合に限り受け付けます。より広い型への変換、`as const`、直前の検査で絞り込んだ値が該当します。Udon の数値型へのアサーション (`5n as UdonInt`) も受け付け、値が収まることをコンパイラが証明できなければ拒否します。それ以外は `as unknown`、`as unknown as T`、`number` 型の値を `enum` とするものも含めて拒否します。代わりに値を検査する (`!== null`、`typeof`、`instanceof`) か、値を作る場所で型を宣言してください。
- 型述語 (`p is T`) は、本体から TypeScript が同じ述語を推論できる場合に限り受け付けます (`typeof`、`instanceof`、`!== null`、判別プロパティの検査を 1 つの `return` で返すなど)。本体が証明しない述語は拒否し、`this is T` と `asserts` シグネチャも拒否します。該当しない場合は `boolean` を返し、値を使う場所で検査してください。
- プロジェクトの `tsconfig.json` の設定にかかわらず、ソースは常に `strict` と `noUncheckedIndexedAccess` を有効にして型検査します。要素の読み取りは、検査するか代わりの値を与えるまで `T | undefined` です。`counts[i]++` や、存在しないかもしれない行を通した書き込みも拒否されます。`const count = counts[i]; if (count !== undefined) counts[i] = count + 1;` のように書いてください。
- `verbatimModuleSyntax` に対応しています。`import type` と書かれていない import は、Node と同じくそのモジュールを残します。TypeScript から削除された `preserveValueImports` と `importsNotUsedAsValues` は拒否します。
- `@ts-ignore`、`@ts-expect-error`、`@ts-nocheck` は拒否します。指令を消して TypeScript のエラーそのものを直してください。
- 作者が書いていない例外をコンパイラは追加しません。例外を投げうる実行時検査はソースに書きます。整数のゼロ除算のように、入力次第で避けようがないものは対象外です。

- Udon ABI と VM の挙動については Unity（6000.0.67f1、Worlds SDK 3.11.0-beta.1）が正です。Unity 層の extern は設計上その多くを拒否しており、UdonSharp の出力は対象外です。コンパイル時の定数畳み込みはコンパイラ本体の中で行います。
- Udon VM や Unity とのビット単位の一致は目標ではなく、コンパイル時の畳み込みも完全一致を保証しません。ランタイム固有の結果についても一致は保証しません。目標は、コンパイラが Unity の数学 extern（`Vector3`、`Quaternion`、`Color`、`Mathf` など）を、教科書的な数学と公開ドキュメントから、数 ulp 以内の精度で畳み込むことです。畳み込みはコンパイラ自身の畳み込み VM で動き、畳み込む Unity の数学 extern は、教科書的な数学による `Mathf`、ベクトル、`Quaternion`、`Color`、`Bounds` の行です。ドキュメントが挙動を定めていないメンバーは呼び出しのまま残ります。畳み込んだ結果は実行時の結果と浮動小数点の下位ビットで異なる場合があります。厳密値や離散値など、ドキュメントが定める結果は影響を受けません。ドキュメントが挙動を定めていない extern は、呼び出しのまま残す方針です。

## ライブラリとしての利用

```ts
import { BatchCompiler } from "@ootr/typeudon";

const compiler = new BatchCompiler();
const result = compiler.transpile({
  sourceDir: "src",
  outputDir: "output/transpiler",
  optimize: true,
});
console.log(result.outputs);
```

公開されるコンパイラは Rust 製のコンパイラ（`rust/`、プラットフォーム別パッケージのバイナリとして配布）で、TypeScript のソースファイルを受け付けます。
TypeScript のランタイム依存は不要です。

`BatchCompiler` は通常、TypeScript の実装ファイルをすべて探索します。特定の Behaviour だけをコンパイルするには、`sourceDir` 相対のパス（例: `["world/Table.ts"]`）を空でない `entryFiles` で指定します。各ファイルは Behaviour を宣言する必要があり、import の解決は通常どおりです。成功すると同じソースディレクトリの前回の生成物を置き換えます。コンパイル中にソースが変わった場合や、その間に同じディレクトリの別のコンパイルが異なる結果を公開した場合は、何も公開しません。複数のソースディレクトリで出力ディレクトリを共有できるのは、プログラム名が重ならない場合だけです。

## CLI の使い方

```bash
typeudon -i src -o output/transpiler
```

オプション:
- `-i`, `--input <dir>`: 入力ディレクトリ（複数指定可）
- `-o`, `--output <dir>`: 出力ディレクトリ（既定値: `output/transpiler`）。入力ごとにその名前のサブディレクトリへ出力します。割り当ては出力ディレクトリの `.typeudon-inputs.json` に記録され、以後の実行でも変わりません。
- `-v`, `--verbose`: 詳細ログ
- `--no-optimize`: コンパイラの任意の最適化を無効にする
- `--no-source-maps` は既定で各 `.tasm` に含まれるソースマップを省きます。
- `--no-slice` は非同期処理のフレーム分割を無効にします。
- `--slice-time-ms <ms>` は分割の目安となる時間を指定します（既定は 5 ミリ秒）。
- `--slice-budget <n>` は分割ごとの命令数を指定します。`--slice-time-ms` と併用した場合は、経過時間を確認する間隔を命令数で指定します。
- `--slice-callees` はループを含む同期呼び出し先も分割します。
- `--compiler-timeout-ms <ms>`: コンパイラのタイムアウト
- `--compiler-binary <path>`: 同梱のコンパイラを差し替える
- `-h`, `--help`: ヘルプを表示

既定では非同期処理を複数のフレームに分けます。分割できないプログラムは分割なしでコンパイルされ、`SLICING_UNAVAILABLE` の警告が付きます。同じバッチの他のプログラムは分割されたままです。CLI で分割を明示的に指定するか、`BatchCompiler.transpile` で `slice` を指定すると、分割できないプログラムはエラーになります。時間で区切る場合は `slice: { timeMs: 5, clockInterval: 100, callees: true }`、命令数で区切る場合は `slice: { budget: 1000 }`、無効にする場合は `slice: false` を使います。

## TASM 成果物

TASM は、コンパイラが書き出す `.tasm` ファイルの形式です。

コンパイラの出力は `.tasm`（`tasm/v3`）です。これは UTF-8 のファイルで、2 本の `---` 行に挟まれた JSON ヘッダで始まり、その後に Udon アセンブリがそのまま続きます。ヘッダは厳密な JSON オブジェクトで、`schemaVersion: "tasm/v3"` と、1 エントリ 1 行で書かれた型付きスカラーの `heap` 初期化子のリストを持ち、後述の `behaviour`、`children`、`owner`、`choices` が任意で加わります。1 行目はちょうど `---` で、ヘッダは次にちょうど `---` である行で終わります。その後に空でないアセンブリ、任意のソースマップ、子プログラムのセクションが続きます。TASM は typeudon-assembly の略です。ルートごとに1ファイルを出力し、`@SubBehaviour` の依存先（コンストラクタ引数による特殊化やネストを含む）は `--- program <name>` 行の後に、それぞれ `"subBehaviour": true` を含む v3 ヘッダ、アセンブリ、任意のソースマップとして格納します。Unity は子プログラムをルートアセット内のサブアセットとして読み込みます。付属ファイルは不要で、ファイルにはコンパイラのバージョンとタイムスタンプが含まれないため、同じ入力からは同じバイト列が得られます。ファイルに含まれるパスは、プロジェクトからの相対パスだけです。CLI とラッパーが既定で付けるソースマップのセクションと、`__typeudon_type_id` および `owner.typeId` の値にあるエントリのパス（パッケージ名も含みます）です（ソースマップは `--no-source-maps` で省けます）。整数のペイロードは 10 進文字列、Single/Double のペイロードは IEEE のビット列をそのまま表す 16 進文字列、文字列は通常の JSON 文字列です。インポーターは固定のスカラー型のみを受け付け、値を適用する前にシンボルとヒープの型を検証します。他の形式は読み込みません。v1/v2 の成果物、生のアセンブリ、未知または重複したヘッダメンバーは拒否されます。

有限の文字列リテラルのユニオン型を持つ `@SerializeField`（private または protected）は、他のシリアライズフィールドと同様にシンボルをエクスポートするため、Inspector には通常のテキストボックスが表示され、他のビヘイビアから名前で読み取れます。コンパイラは `.tasm` のヘッダ（`choices`）にそのリテラルを列挙し、保存された値がその中にない場合は、インポーターのビルド時およびプレイモードの検証が停止します。実行時には文字列のままで、そのユニオンに含まれる定数のデフォルト値が必要です。それ以外の `@SerializeField` と `@UdonSynced` のフィールドには、リテラル型、リテラルのユニオン（null 許容の文字列ユニオンを含む）、列挙型を指定できません。エクスポートされた変数にはストレージ型のどんな値でも設定できるためです。`number`、`string`（`@SerializeField` では `string | null`）、`boolean` を宣言し、値はコードで確認してください。サブクラスでこれらのフィールドを再宣言する場合は、同じ型にしてください。

選択肢には対になっていない UTF-16 サロゲートを含められます。選択肢は、チェッカーから Inspector、保存されたシーンやプレハブ、ビルド検証まで UTF-16 コードユニットのまま保持されます。デフォルト値は有効なテキストでなければなりません。対になっていないサロゲートを含むデフォルト値は、その種の文字列リテラルにヒープ表現ができるまで拒否されます。

この表現のために、ヘッダメンバー `choices` は、該当するフィールドごとに 1 エントリを持つリストで、各エントリは `field` と `values` だけを持つオブジェクトです。コンパイラはすべての文字列を ASCII で書き、それ以外の文字は `\uXXXX` でエスケープするため、対になっていないサロゲートもコードユニットが保たれます。インポーターは、Newtonsoft.Json が対になっていないサロゲートのエスケープを U+FFFD に置き換えてしまうため、これらの文字列を独自のリーダーで読み取ります。`field` は、エクスポートされた `SystemString` のヒープシンボルを指し、その初期化子は `values` のいずれかです。インポーターはメタデータとヒープの関係（シンボルがエクスポートされていることを含む）を検証し、ビルド検証は各インスタンスに保存された値を `values` と照合します。アセンブリにはこのメタデータの痕跡は残りません。

`@UdonBehaviour({ syncMode: "None" | "Continuous" | "Manual" })` を指定したビヘイビアクラスは、コンポーネントの同期モードを宣言します。プログラム自身はこれを設定できません。コンパイラはそれをヘッダメンバー `behaviour` に載せます。これは `syncMode`、`namespace`、`specializes`（コンストラクタ引数で特殊化したサブビヘイビアのプログラムが、どのクラスの変種かを示します。インポーターがそのスタブを書かないように、バッチコンパイラが書きます）を持つオブジェクトで、いずれも省略できます。所有者を保持するサブビヘイビア（`@Owner private readonly hub!: Hub | null;`）は、そのエクスポート変数の名前をヘッダメンバー `owner` に指定し、インポーターがそこに所有者のビヘイビアを設定します。モードを指定しない場合（`@UdonBehaviour()` または `{}`）は、UdonSharp の `Any` と同様に、コンポーネントは Unity での設定のままになり、何も指定しない場合はメンバーを省略します。`@UdonBehaviour({ namespace: "My.World" })` は、インポーターがプログラム用に生成する U# スタブをその C# 名前空間に置きます（ドット区切りの ASCII 識別子で、キーワードは使えず、100 文字以内です）。スタブのファイルは生成フォルダー内の `ns.My.World/<Class>.cs` になります（UdonSharp はファイル名がクラス名と同じであることを必要とするため、名前空間はフォルダーで表します）。バッチコンパイラはその出力に `<Class>.<Namespace>.tasm` という名前を付けるので、同じクラス名を 2 つの名前空間に置けます。インポーターはファイル名の最初のドットより前をクラス名とします。プレイモードに入るときにも実行されるビルド検証は、`SyncMethod` が異なるコンポーネントを拒否するため、誤ったモードがワールドに届くことはありません。インポーターは、未知のフィールド、空のオブジェクト、ドット区切りの ASCII 識別子でない名前空間、上記 3 つ以外のモード、`None` と `.sync` ディレクティブの併用を拒否します。

`unity/` パッケージ（`jp.ootr.tasm`）は Unity 6（6000.0）を対象とし、VRChat Worlds SDK `^3.11.0-beta.1`（`com.vrchat.base`、`com.vrchat.worlds`）に依存します。これは執筆時点ではプレリリースの SDK です。Unity 6000.0.67f1 と SDK 3.11.0-beta.1 で検証しています。この TASM インポーターは、コードをアセンブルし、ヒープの初期化子を適用して、インポートされたアセットにプログラムをシリアライズします。生のアセンブリと v1 の `.tasm` ファイルはサポートされず、不正なヘッダは拒否されます。

ラッパーが呼び出すコンパイラの CLI は `typeudon-rust-spike --batch <out-dir> --batch-receipt-v2 [--optimize true|false] [--jobs <n>] [--source-maps] [--sources-from <list>] <input.ts>...` です。`--jobs` は同時にコンパイルするソース数を指定します（既定値: 利用可能なコア数、最大 8）。出力は `--jobs` に依存しません。ビヘイビアクラスを宣言しているファイルごとに `<ClassName>[.<namespace>].tasm` を書き出し、`typeudon-batch/v2` のマニフェストを出力します。マニフェストの内容は、`outputs`（`source`、`className`、`tasmPath`、`tasmSha256`、`abiCalls`（エディターの事前チェック用の配列）、`namespace`（名前空間の宣言時のみ）、`warnings`。バッチ内の別のプログラムから派生させたプログラムには `specializes` が付き、その `className` はプログラム自身の名前、`source` はクラスを持つファイルです。`warnings` は `{code, message}` の配列で、報告するものがなければ空であり、必須です。これがない出力はラッパーが拒否します）、`skipped`（独立したプログラムを出力しない元のエントリ）、`failures`（`source`、`error`、判明している場合は `stage`、`code`、`sourcePath`、`location`）です。v2 の `receipt` は、送信順のエントリ、同一ソースの別名、ヘルパー、バンドル・特殊化されたプログラム、派生プログラムの要求と確定した出力を完全に対応付けます。現在のコンシューマは、出力を公開したり完全な生成結果として扱ったりする前に、この receipt と実際の成果物のバイト列を検証します。進捗レコードは欠けた対応付けの代わりにはなりません。`--batch-receipt-v2` を指定しない生の CLI は従来の v1 を出力しますが、これは過去の成果物・診断の証跡用であり、現在の完全な生成結果を証明しません。生の UASM は引き続き内部の診断用表現です。

`--source-maps`（単一ファイルでは `--source-map`）は、`.code_end` の後にソースマップのセクションを追加します。各 `EXTERN` のアドレスに対応する TypeScript の位置を列挙します。

```text
--- sourceMap
source 0 src/Door.ts
8 0:10:5
32 0:11:5
```

各 `source <index> <path>` 行は、プロジェクトルート（`tsconfig.json` がある最も近いディレクトリ）からのパスでファイルを示します（`%`、改行、UTF-8 でないバイトは `%XX` と書きます）。各 `<address> <source>:<line>:<column>` 行は、1 始まりの行と UTF-16 の列を示します。インポーターは不正な形式のセクションを拒否し、アセンブルしません。複数のファイルをリンクしたプログラムは、位置を持つファイルをそれぞれ示し、別のファイルのクラスから継承したメンバーは基底クラスのファイルに置かれます。後段のコンパイラがプログラムを印字し直した場合は、印字し直したテキストとリンク済みテキストのトークンを対応付けて各 `EXTERN` を配置します。段が生成したテキストにあるものや、対応するトークンが 4 つ未満しか続かない範囲にあるものは位置を持ちません。リンカーが印字し直した行の中の位置は、プリンターがその行でそれより前に置いた最後の構文の位置になります。フラグがなければ `.tasm` は変わりません。`typeudon` CLI と `BatchCompiler` はこのセクションを要求します。省くには `--no-source-maps`（または `sourceMaps: false`）を指定してください。

### 数学関数

`Math.sin`、`cos`、`tan`、`asin`、`acos`、`atan`、`atan2`、`sinh`、`cosh`、`tanh`、`exp`、`log`、`log10` は Udon の `System.Math` extern にコンパイルされます。ECMAScript はこれらの桁を実装に委ねているため、Node と最後の数ビット（数 ulp）が異なることがあります。`Math.cbrt`、`log2`、`expm1`、`log1p`、`asinh`、`acosh`、`atanh` には Udon の extern がないため、上の extern を組み合わせた教科書的な式（数 ulp 以内）にコンパイルされます。`.tasm` には第三者表示を入れる場所がないため、コンパイラの出力に第三者のコードは含まれません。

## Unity のセットアップ

配布して使うのはコンパイル済みの `.tasm` ファイルだけです。Unity 側で TypeScript をコンパイルすることはありません。

1. ALCOM または Creator Companion で VRChat Worlds SDK `3.11.0-beta.1` 以降（Unity 6000.0）をインストールします。
2. `jp.ootr.tasm`（「TASM Importer」）を導入します。リポジトリ `https://o-tr.github.io/vpm/vpm.json` を ALCOM または Creator Companion に追加するか、`vpm-v<version>` リリースの `release.zip` をダウンロードして ALCOM の「zip からパッケージを追加」を使います。チェックアウトしたものを使う場合は、Unity の Package Manager で「ディスクからパッケージを追加」を選び、`unity/package.json` を指定します。
3. TypeScript をコンパイルし（`typeudon -i src -o output/transpiler`）、`.tasm` ファイルを `Assets`（またはプロジェクトのパッケージ）にコピーします。
4. 次のどちらかの方法でオブジェクトにプログラムを載せます。
   - `UdonBehaviour` コンポーネントを追加し、プログラムソースとして `.tasm` アセットを選びます。シリアライズされたフィールドはそのコンポーネントの Inspector に表示されます。
   - または、生成されたスタブコンポーネント（`.tasm` と同名のクラス。後述）を追加します。UdonSharp がスタブをコンパイルした後にエディターがそのプログラムをコンパイル済みのものに差し替え（後述）、フィールドはスタブコンポーネントで編集します。UdonSharp のコードがビヘイビアへの型付き参照を持つときに使います。
5. UdonSharp のコードを独自のアセンブリ定義に置く場合は、そのアセンブリ定義の参照に `jp.ootr.TASM.Generated` を追加してください。生成されたスタブはこのアセンブリにあり、自動で参照するのは定義済みアセンブリだけです。

インポーターが読むスキーマは `tasm/v3` だけです。「Unknown TASM schema」が出たら、ファイルは別バージョンのコンパイラから来ています。インストールしたパッケージに合うバージョンのコンパイラで再コンパイルしてください。SDK パッケージのバージョンが変わると、すべての `.tasm` は自動で再インポートされます。

## UdonSharp から TypeUdon のビヘイビアを呼び出す

Unity のインポーター（`unity/`）が、コンパイルされた各ビヘイビアの U# 側を生成します。`Assets` または `Packages` 以下の各 `.tasm` について、TypeUdon クラスと同じ名前のスタブ `UdonSharpBehaviour` を、プロジェクト自身のパッケージ `Packages/jp.ootr.tasm.generated` に書き出し、Unity と UdonSharp がコンパイルできるようアセンブリ定義と U# アセンブリ定義も作ります。手作業でコピーするものはありません。プログラムがなくなったスタブは次のインポートで削除されます。このパッケージはコミットしてください。スタブを名指しするスクリプトはこれがないとコンパイルできず、コンパイルエラーがあると Unity はインポーターを読み込めないため、フォルダーのない新しいクローンでは生成できなくなります。インポーターは CRLF でチェックアウトされた `.tasm`（`core.autocrlf` を使う git）を LF と同じように読みます。`.gitattributes` に `*.tasm -text` を追加すれば、ファイルをバイト単位でそのまま保てます。プログラムには名前付きパッケージ（最も近い `package.json` の `name`）が必要です。ない場合は型 ID を持たず、スタブも書き出されません。クラス名は C# の識別子でなければなりません（`$Counter` は TypeScript のクラスとしては有効ですが、スタブは作られません）。クラスと同名の自作のスクリプトが置き換えられることはなく、インポーターはそれを報告して何も書き出しません。

```ts
// Counter.ts (TypeUdon)
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class Counter extends TypeUdonBehaviour {
  Start(): void {}
  public add(by: number, label: string): number { return by + label.length; }
}
```

```csharp
// Any UdonSharp script
public Counter counter;   // the generated stub; its component runs Counter.tasm
void Interact() { double sum = counter.add(2.0, "ab"); }
```

スタブは TypeUdon クラスと同じ型付きメソッドを持ちます。対象は、パラメータと結果が `number`（`double`）、`boolean`、`string`、`UdonInt` 系のスカラー（`int`、`uint`、`long`、`ulong`、`byte`、`float`）であるエクスポート済みの public インスタンスメソッドと、`GameObject`、`Transform`、`VRCPlayerApi` のパラメータまたは結果です。`bool[]`、`string[]`、`int[]`（`UdonInt`）の配列パラメータは穴のない配列として渡され、プログラムはすべての位置を要素として読みます。`number[]` のパラメータは、U# からは作れない形でプログラム間の共有に使われるため扱えません。代わりに `UdonInt[]` を使うか、読み取るだけのメソッドなら `number[][]` を使ってください（配列の配列を保持・変更するメソッドは除外されます）。`double[]` の戻り値は扱えます。`GameObject`、`Transform`、`VRCPlayerApi` の配列は、要素が null になり得るかどうかにかかわらず `GameObject[]`、`Transform[]`、`VRCPlayerApi[]` として受け取ります。C# では両者の型が同じなので、TypeScript 側で要素が null にならない配列には null を入れないでください。これらの配列を返すメソッドの戻り値は `object[]` です。配列ではなく要素ごとにキャストしてください（`(Transform)found[0]`）。プログラムは引数の配列のコピーを使うので、メソッドが配列を保持したり変更したりしても、呼び出し側の配列は変わりません。配列の戻り値は位置の配列として返り、要素のない位置は要素型の既定値として読まれます。扱えないメソッド（null 許容・省略可能・レコードのパラメータ、その他の型の配列、その他の Unity 型）は除外され、名前が `// Not generated:` コメントに列挙されるほか、スタブの書き出し時に Console に表示されます（`Assets` のプログラムは警告、パッケージのプログラムは通常のメッセージ）。UdonSharp から呼び出すには、TypeUdon のクラスに、単純なパラメータを取って他のメソッドを呼ぶメソッドを追加してください。Unity のイベントハンドラはエクスポートされず、現れることはありません。C# のキーワードと同名のメソッドは別の綴り（`@default`）に置き換えられます。スタブはフィールドを宣言しません。スタブのフィールドがあると、UdonSharp がその C# 既定値（`0`、`null`）をプログラムの初期値や Inspector の値に上書きするためです。UdonSharp からプログラムのフィールドを読むには、TypeUdon クラスにそれを返すメソッドをエクスポートしてください。ジャグ配列（`T[][]` とそれより深いもの。要素型は `double`、`bool`、`string`、`int`）は UdonSharp の型付けどおり `double[][]` などとして渡されます。要素が内側の配列（空でもよい通常の型付き配列）である `object[]` です。プログラムは内側の配列のコピーを受け取り、返します。そのため、スタブの呼び出し側が呼び出し後に内側の配列を変更しても、プログラム側の配列は変わりません。ジャグ配列を返すメソッドは、すべての return が内側の配列まですべて配列リテラルで書き下している場合に限りエクスポートされます（コピーでは `[row, row]` のような行の共有が失われるためです）。TypeScript には多次元配列型がなく、`T[,]` はモデル化しないので、スタブが宣言することはありません。`T[][]` を使ってください。

U# のコードは他のビヘイビアと同じようにスタブを参照でき、UdonSharp はその呼び出しを、ターゲットに対する通常の `SetProgramVariable`/`SendCustomEvent`/`GetProgramVariable` にコンパイルします。ターゲットの変数名はプログラムのエクスポート名と一致します。ジェネレーターは UdonSharp のカウンターが揃うよう、隠しメソッド `typeudon_gap_<n>` を追加します。Unity エディタースクリプトの `TASMStubSwap` は、UdonSharp がスタブのプログラムをコンパイルした後（インポート後 90 秒間ポーリングします）と各ビルドの前に、スタブのプログラムアセットがある状態で（インポーターが `Packages/jp.ootr.tasm.generated/Counter.asset`、名前空間付きのスタブなら `ns.<Namespace>/Counter.asset` を、スタブの隣に安定した guid で作成します。プロジェクトにそのスタブのプログラムアセットが既にある場合は作成せず、スタブと一緒に削除されます）、スタブのプログラムの上に `Counter.tasm` のプログラムを格納します。これが実行されるまでは、スタブへの呼び出しはエラーをログに出してゼロ値を返します。`Counter` フィールドに割り当てるのはスタブコンポーネントのオブジェクトであり、TASM だけのオブジェクトではありません。差し替えの際に、UdonSharp がスタブのクラスに与えた型 ID を引き継ぐため、ビルドしたワールドでは U# の `GetComponent<Counter>()`、`GetComponentInChildren<Counter>()`、`GetComponentInParent<Counter>()`、`GetComponents<Counter>()`、`GetComponent<UdonSharpBehaviour>()` がこのコンポーネントを見つけます。

Inspector でのフィールド設定には制限があります。スタブで配置したコンポーネントでは UdonSharp の Inspector にシリアライズフィールドが表示されないため、インポーターがそのプログラムのフィールドをオブジェクトのヘッダーの下に表示します（数値、真偽値、文字列、ベクトル、色、Unity オブジェクト参照。それ以外の型は表示しません）。Reset ボタンでフィールドをプログラムの初期値に戻せます。シーン内ではビルドしたワールドでそこで設定した値が使われ（数値フィールドで確認済み。プレハブアセットとスタブのプレハブインスタンスは未確認）、シーン内のコンポーネントの値がプログラムが現在宣言している型と異なる場合、ビルドは拒否されます。`.tasm` を実行する通常の `UdonBehaviour` には表示されます。そのオブジェクトを Inspector で開くと、値が保存されていない各変数には、まずプログラムの初期値が保存されます（表示中のコンポーネントのプログラムソースが変わり、新しく保存された値がすべて `0`、`false`、`null` の場合は、それらも置き換えます）。他のシリアライズ値と同様に、その後ソースの初期化子を変えても保存済みの値は残ります。以前のバージョンのインポーターで Inspector に `0`、`false`、`null` が保存されたコンポーネントは、設定し直すまでその値のままです。プレハブアセットが古いプログラムの内部変数 `__` を保存している場合もビルドは拒否されます（コンポーネントを持つオブジェクト（子の場合はプレハブ内のその子）を Inspector で選択すると更新されます）。そのような通常の `UdonBehaviour` が、プログラムがフィールドに宣言する型と異なる型の null でない値を保存している場合、ビルドは拒否されます。

スタブを使わないコード向けの、スタブの土台となる型なしの契約は次のとおりです。パラメータのないメソッドは自身の名前で発火します（`SendCustomEvent("touch")`）。パラメータのあるメソッドは `__<n>_<name>` で発火し、引数は `SetProgramVariable("__<n>_<param>__param", value)` で渡します（値の C# 型は変数の型と厳密に一致する必要があります。`number` なら `double`、`UdonInt` なら `int`）。結果は `GetProgramVariable("__<n>_<exported name>__ret")` で取得します。番号は名前ごとのカウンターで、クラスのメソッドとパラメータごとに進むため、public メソッドだけからは導けません。正確な名前は、コンパイルされたビヘイビアの `__typeudon_type_id` 変数（エクスポートされた各メソッドを `label(parameter:kind,...)->result:kind;` の形で列挙）か、生成されたスタブから読み取ってください。TypeUdon のメソッドが投げた値は UdonSharp へ渡せません。完了状態は `__typeudon_completion_kind`（`0` は正常終了）、`__typeudon_error_name`、`__typeudon_error_message`、`__typeudon_exception_packet` にあります。

SDK イベント（`Start` や `Update` など）から外に漏れた例外は、ビヘイビア名・イベント名・投げられた値を含めて `Debug.LogError` で一度だけ出力されます。完了状態は引き続き取得でき、ビヘイビアは無効化されません。エクスポートされたカスタムイベントは呼び出し元が例外を捕捉する可能性があるため、完了状態の伝達のみを行います。診断にはホストの数値書式を使い、安全に文字列化できない値には代替表示を使います。

## スタブの使い方

スタブは公開されている .NET と Unity のドキュメントに従い、互換性の制約を明示します。たとえばスタブの `Mathf.Abs(Int32.MinValue)` は常に `OverflowException` を投げます。これはスタブの仕様であり、すべての Unity ランタイムでの挙動を保証するものではありません。

スタブは次のようにモジュールごとに import してください。`@ootr/typeudon/stubs`（まとめ import）はコンパイラが拒否します。

```ts
import { UdonTypeConverters } from "@ootr/typeudon/stubs/UdonTypes";
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
```

## プロジェクト構成

```
rust/                   # Rust compiler (CLI, frontend, typed HIR, backend)
src/
├── transpiler/         # compiler wrapper and batch file discovery
├── stubs/              # UdonSharp-compatible TypeScript stubs
└── cli/                # Node CLI invoking the compiler wrapper
unity/                  # Production TASM importer
```

## プラットフォームパッケージのビルド

`pnpm build:package`（または `node scripts/build-rust-tools.mjs <target>`）は、Rust コンパイラを `packages/<target>/dist/bin` にビルドします。Linux ターゲットと、ホスト以外のターゲットは `cargo zigbuild` でビルドします（`cargo-zigbuild` と `ziglang` をインストールし、たとえば `uv tool install cargo-zigbuild --with ziglang` で入れて、`zig` を `PATH` に通してください）。Linux のバイナリは glibc 2.17 を下限としてリンクされます。

## ビヘイビアとバッチコンパイル

### ビヘイビアの宣言

ビヘイビアは、明示的な宣言からのみコンパイルされます。

```ts
// ScoreBoard.ts — the file is named after the class
import { UdonBehaviour } from "@ootr/typeudon/stubs/UdonDecorators";
import { TypeUdonBehaviour } from "@ootr/typeudon/stubs/TypeUdonBehaviour";

@UdonBehaviour()
export class ScoreBoard extends TypeUdonBehaviour {
  Start(): void {}
}
```

- **ルートビヘイビアには 3 つすべてが必須です。** クラスは `@UdonBehaviour()` を持ち、`TypeUdonBehaviour` を（直接、または自作の基底クラス経由で）継承し、ファイル名から `.ts` を除いたものと同じ名前でなければなりません。名前の一致は大文字・小文字を区別します。
- **フォールバックはありません。** 通常のクラスがビヘイビアとして選ばれることはありません。デコレーターのない `TypeUdonBehaviour` の具象サブクラスはサブビヘイビアになり得ますが、デコレーターのない抽象基底クラスは単独のプログラムにはなりません。ビヘイビアが使うクラス、関数、基底クラスは、これまでどおりそのビヘイビアにコンパイルされます。
- **1 ファイルにつき 1 プログラム。** 1 つのファイルから生成されるプログラムは最大 1 つです。同じファイルで宣言された他のビヘイビアはコンパイルされないため、それぞれを名前に合ったファイルへ移してください。
- **クラスはファイル名で選ばれます。** `--method` は単一のメソッドをコンパイルします。

### バッチコンパイル

- **未知の型は致命的です。** 認識できない TypeScript の型名は `object` にフォールバックせず診断になり、ラッパーはそれを `CompilerError` として送出します。
- **バッチのソース探索。** バッチはソースディレクトリ以下のすべての `.ts` ファイルを集め、`cli`、`stubs`、`test`、`tests`、`__tests__`、`node_modules` という名前のディレクトリを、深さにかかわらず除外します。この一覧を置き換えるには `excludeDirs` を渡します（`[]` ならすべて含めます）。ツリー内で見つかった `.ts` ファイルやディレクトリへのシンボリックリンクはたどられず、黙って省略されることなくバッチが失敗します。渡すソースディレクトリ自体はリンクでも構いません。その下のものは何も省略されないためです。
- **バッチのエラーは伝播します。** 読み取り不能や構文エラーなどでヘルパーと確定できない入力は通常のコンパイル処理に進みます。プログラムやその依存先のエラーは失敗として報告されます。

### コンパイラのラッパー

このパッケージは Rust コンパイラ（`typeudon-rust-spike --batch`）を駆動します。呼び出し側への影響は次のとおりです。

- `./compiler` は `BatchCompiler`、`runCompiler`、`CompilerError` をエクスポートします。CLI のフラグは `--compiler-binary` と `--compiler-timeout-ms` です。
- 失敗は `CompilerError.diagnostics`（`source`、`message`、`stage`、`code`、`sourcePath`、`location`）として届きます。`code` は、コンパイラが失敗を確実に分類できる場合にのみ設定されます。
- ファイルのプログラムは、ファイル名と同じ名前（大文字・小文字を区別）で、`@UdonBehaviour()` を持ち `TypeUdonBehaviour` を継承するクラスです。同じホスト基底クラスを継承するデコレーターのない具象クラスは、`@SubBehaviour` フィールドで保持される場合に限り、埋め込みのサブビヘイビアプログラムになります。ヘルパーと確定したファイルは単独のリンク・型検査・変換より前にスキップされます。プログラムからインポートされたヘルパーは依存先として引き続き検査されます。プログラム名が同じ、または大文字・小文字だけが異なる 2 つのソースは、どちらも失敗として報告されます。
- `compilerOptions`（`paths`、`pathsBasePath`）は `TypeError` で拒否されます。モジュールパスは各エントリファイルに最も近い `tsconfig.json` から取得され、Udon のスタブは組み込みです。アンビエントな `.d.ts` ファイルはエントリファイルではなく、インポートまたは参照されたときにのみ使われます。
- 各出力の `warnings` には、バックエンド差異の警告や、分割なしでコンパイルしたプログラムの `SLICING_UNAVAILABLE`、最適化後のプログラムが拒否されたため最適化なしでコンパイルしたプログラムの `optimizer/not-applied` が入ります。実行ごとのメソッド選択は Rust CLI の `--method` でのみ可能です。

## 参考資料

- https://github.com/vrchat-community/creator-docs
- https://github.com/vrchat-community/UdonSharp

## コントリビュート

変更の提出前に [CONTRIBUTING.md](CONTRIBUTING.md) の [DCO](DCO) と [CLA](CLA.md) の要件を確認してください。

## ライセンス

Rust コンパイラは [GPL-3.0-or-later](rust/LICENSE) と [追加許諾](rust/LICENSE-EXCEPTION) のもとで公開します。Node.js ラッパー、TypeScript スタブ、Unity Importer は [MPL-2.0](LICENSE) を維持します。第三者のライセンス条件は [NOTICE](NOTICE)、コンパイラの対応ソースの取得方法は [rust/README.md](rust/README.md) を参照してください。

**コンパイル出力について。** コンパイルされた `.tasm` には、コンパイラが自身のソースから生成・挿入するコード（数値・BigInt・文字列・Math 関数のヘルパー、正規表現オートマトンなど）が含まれます。出力例外により、そのコードは、コンパイル出力およびそこから派生した形態において、ソースコードの提示、ライセンス表示、帰属表示を必要とせず、利用者が選ぶ条件で利用・配布できます。利用者自身のソースコードや、コンパイル対象に含まれるサードパーティのコードの条件は変わりません。コンパイラの追加許諾は [rust/LICENSE-EXCEPTION](rust/LICENSE-EXCEPTION) にあり、[NOTICE](NOTICE) には別途、インポーターがUnityプロジェクトに生成するファイル（生成スタブパッケージとプログラムアセット）に対するMPLの追加許諾があり、それらはコミット・配布を含め利用者が選ぶ条件で扱えます（ただし `NOTICE.txt` と UdonSharp から適応したレイアウトは UdonSharp の MIT ライセンスのままで、その表示を添えて配布します）。これらの追加許諾は、コンパイラ、インポーター、スタブ自体を配布する際のライセンス条件を変更しません。
