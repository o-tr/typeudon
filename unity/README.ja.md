# TASM Importer

`.tasm` ファイルを Udon プログラムとして VRChat ワールドプロジェクトに読み込むパッケージです。`.tasm` はコンパイル済みの
Udon プログラムを 1 つにまとめたファイルです。このパッケージは読み込みだけを行うので、コンパイラなどほかのツールは要りません。

通常は、`.tasm` を同梱したワールド用アセットの依存パッケージとして導入されます。

[English](README.md)

## 必要な環境

- Unity 6000.0（6000.0.67f1 で確認）
- VRChat Worlds SDK 3.11.0-beta.1 以降の 3.x（beta.1 と beta.3 で確認）。Unity 2022.3 と SDK 3.10.x には対応していません。

2026 年 12 月時点で SDK 3.11 はオープンベータです。ALCOM と Creator Companion では、プレリリースのパッケージを表示する設定に
すると選べます。既存のプロジェクトを Unity 6 に移行すると元に戻せないので、先にバックアップを取ってください。

## 導入

リポジトリ <https://o-tr.github.io/vpm/vpm.json> を ALCOM または VRChat Creator Companion に追加し、プロジェクトに
「TASM Importer」を追加してください。必要な SDK パッケージも一緒に入ります。

## 使い方

1. `.tasm` ファイルを `Assets` 以下、またはパッケージの中に置きます。
2. オブジェクトに `UdonBehaviour` を追加し、プログラムソースに `.tasm` ファイルを指定します。
3. プログラムのフィールドを Inspector で設定します。

UdonSharp から呼び出すときは、ファイルと同じ名前のクラスを使います
（`Door.My.World.tasm` なら `My.World.Door`）。インポーターが `Packages/jp.ootr.tasm.generated` に
スタブを生成します。スタブを使うスクリプトはこのフォルダがないとコンパイルできないため、プロジェクトと一緒にコミットして
ください。UdonSharp のコードに独自のアセンブリ定義がある場合は、参照に `jp.ootr.TASM.Generated` を追加してください。

### 自分のパッケージに `.tasm` を同梱する場合

- `vpmDependencies` に `jp.ootr.tasm` を追加します。
- 最も簡単なのは、`UdonBehaviour` のプログラムソースに `.tasm` ファイルを指定したプレハブを同梱する方法です。`.tasm` ファイルと
  その `.meta` ファイル、プレハブを同梱します。スタブは要りません。
- パッケージ内の U# コードがプログラムのクラス名を使う場合は、スタブも同梱してください。導入直後の最初のコンパイルは
  インポーターより先に動くためです。生成済みのプロジェクトの `Packages/jp.ootr.tasm.generated` から `Door.cs` をコピーし、
  アセンブリ定義と U# アセンブリ定義があるフォルダで `Door.tasm` の隣に置きます。その `Door.cs` の UdonSharp プログラムアセットも
  パッケージ内に作り、プレハブではそれを使ってください。同梱されたスタブのプログラムアセットは、インポーターでは
  作成しません。名前空間付きのプログラムではこの方法は使えません。

## 困ったとき

- 「Unknown TASM schema」と表示される: ファイルが別のバージョンのパッケージ向けです。両方を更新してください。
- 読み込んだファイルの Inspector にエラーが出る: ファイルが壊れているか、より新しい SDK が必要です。

## ライセンス

[Mozilla Public License 2.0](LICENSE) です。UdonSharp（MIT）のクレジットと、インポーターが生成するファイルを自由な条件で
利用できる許諾は [NOTICE](NOTICE) にあります。

本プロジェクトは独立したもので、VRChat Inc. および Unity Technologies とは提携しておらず、承認も受けていません。
