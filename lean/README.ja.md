# Lean で証明を検証する

[English](README.md) · **日本語**

最悪の場合の必要項数を示す主定理は [Spectral.logBudget](Spectral/Complexity.lean) です。どの順序で入力や近似則を選ぶかは [Spectral.Sufficient](Spectral/Model.lean) に定義されています。項数の上限はすべての正の次元で共通です。各入力について、選んだ距離のすべての閾値に同じ近似則を使います。射影距離では、さらにすべての方向で同じ近似則を使います。

## 検証を再現する

Elan と Python 3 をインストールし、リポジトリのルートから以下を実行します。ツールチェーンとマニフェストで Lean 4.36.0、mathlib v4.36.0、依存パッケージのバージョンを固定しています。初回はネットワーク接続が必要です。

```sh
cd lean
lake exe cache get
python3 verify.py
```

[verify.py](verify.py) は `lake build` に続いて `lake env lean Audit.lean` を実行します。[ルートモジュール](Spectral.lean)は証明とテストを含む全 15 モジュールを読み込みます。[Audit.lean](Audit.lean) には 293 件の公開宣言を列挙しています。

検証スクリプトは、各宣言が間接的に依存する公理まで確認します。許容する公理は `propext`、`Classical.choice`、`Quot.sound` の 3 つです。検査結果の欠落や、`sorryAx` を含む許容範囲外の公理への依存があれば検証は失敗します。新たに定理を公開するときは、この一覧にも追加してください。

ビルド後に定理の主張や仮定を読むには、`lean/` ディレクトリで以下を実行します。

```sh
lake env lean --stdin <<'LEAN'
import Spectral
#print Spectral.Sufficient
#print Spectral.LogBudget
#check Spectral.projectionBound
#check Spectral.rectangleBound
#check Spectral.exists_quadrature
#check Spectral.worst_lower_bound
#check Spectral.logBudget
#check Spectral.matrixWorstBudget_eq
LEAN
```

## [証明草稿（英語）](../docs/proof.md)と Lean の対応

以下の宣言はすべて `Spectral` 名前空間にあります。

| 証明の内容 | 対応する定理・モジュール |
|---|---|
| §1 実対称行列に対する同時分布と最小必要項数の一致 | [MatrixInput.gaussian_joint, matrixSufficient_iff, matrixWorstBudget_eq](Spectral/MatrixModel.lean) |
| §1 距離の不等式と半径の独立性 | [Distances](Spectral/Distances.lean)、[単体への変数変換](Spectral/GammaDirichlet.lean) |
| §2 全固有値が等しい場合、射影分布の無原子性、スケール変換 | [PublicSection2](Spectral/PublicSection2.lean) |
| §2 モーメント一致による項の相殺と低周波評価 | [MomentBound](Spectral/MomentBound.lean) |
| §2 主張 A、両距離の上界 | [projectionBound, rectangleBound](Spectral/ProjectionBound.lean)、[16 を境にした場合分け](Spectral/ConstantsQ16.lean) |
| §3 正の重みを持つ求積則 | 対称作用素の圧縮による [exists_quadrature](Spectral/Quadrature.lean)、直交多項式による [exists_quadrature_orth](Spectral/QuadratureOrth.lean) |
| §4 主張 B | [ラプラス変換の評価](Spectral/LowerLaplace.lean)、[worst_lower_bound](Spectral/LowerBound.lean) |
| §5 最悪の場合の必要項数のオーダーと境界例 | [logBudget, unitBudget, fixedBudget](Spectral/Complexity.lean) |
| 厳密な昇順の入力で両端の固有値を保持する場合 | [Fixed.exists_fixed](Spectral/QuadratureFixed.lean) |

上界の主証明では、 $q\le 32$ の範囲で確率の差が 1 以下であることを使います。別証明では、草稿に沿って $q\ge 16$ で成り立つより精密な中間評価を検証しています。どちらからも同じ最終上界が得られます。必要項数が対数オーダーになることの証明には、作用素を圧縮する構成を使います。上界の定数はスペクトル比に依存せず、下界の正の定数はスペクトル比に依存してもよいという結果です。

形式証明は厳密な実数演算を前提とします。Python 実装の正しさ、数値反転の精度、実験で観測した最大誤差は保証の対象外です。
