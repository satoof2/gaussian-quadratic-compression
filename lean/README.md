# Checking the proofs

**English** · [日本語](README.ja.md)

Start with [Spectral.logBudget](Spectral/Complexity.lean) for the worst-case result and [Spectral.Sufficient](Spectral/Model.lean) for its quantifiers. A budget must work in every positive dimension. For each input, one rule must cover every threshold in the chosen metric. In the projection metric this covers every direction as well.

## Reproduce the check

With Elan and Python 3 installed, run these commands from the repository root. The toolchain and manifest pin Lean 4.36.0, mathlib v4.36.0 and its dependencies. The first run needs network access.

```sh
cd lean
lake exe cache get
python3 verify.py
```

[verify.py](verify.py) runs `lake build` and then `lake env lean Audit.lean`. The [root module](Spectral.lean) imports all 15 proof and test modules. [Audit.lean](Audit.lean) lists 293 public declarations. The script checks each transitive axiom report against the allowed set of `propext`, `Classical.choice` and `Quot.sound`. A missing report or an extra axiom, including `sorryAx`, fails the check. Add new public results to the list when extending the project.

To read the actual statements and their assumptions after building, run the following in this directory.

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

## Guide to the [proof draft](../docs/proof.md)

Names below are in the `Spectral` namespace.

| Result | Lean entry points |
|---|---|
| §1 Joint law for real symmetric matrices and equality of budgets | [MatrixInput.gaussian_joint, matrixSufficient_iff, matrixWorstBudget_eq](Spectral/MatrixModel.lean) |
| §1 Distance inequalities and radial independence | [Distances](Spectral/Distances.lean) and [the simplex change of variables](Spectral/GammaDirichlet.lean) |
| §2 Constant spectra, atomless projections and rescaling | [PublicSection2](Spectral/PublicSection2.lean) |
| §2 Moment cancellation and low frequencies | [MomentBound](Spectral/MomentBound.lean) |
| §2 Claim A, both metrics | [projectionBound, rectangleBound](Spectral/ProjectionBound.lean) and [the split at 16](Spectral/ConstantsQ16.lean) |
| §3 Positive quadrature | [exists_quadrature](Spectral/Quadrature.lean) by compression of a symmetric operator and [exists_quadrature_orth](Spectral/QuadratureOrth.lean) by orthogonal polynomials |
| §4 Claim B | [Laplace transform estimates](Spectral/LowerLaplace.lean) and [worst_lower_bound](Spectral/LowerBound.lean) |
| §5 Worst-case order and boundary cases | [logBudget, unitBudget, fixedBudget](Spectral/Complexity.lean) |
| Endpoint retention for strictly increasing inputs | [Fixed.exists_fixed](Spectral/QuadratureFixed.lean) |

The main upper-bound proof uses the trivial probability bound through order 32. The companion proof checks the sharper intermediate estimates from order 16 in the draft. Both give the same final bound. The logarithmic budget theorem uses the operator construction. Its upper constant is independent of the spectral ratio, and its positive lower constant may depend on that ratio.

The formal results concern exact real arithmetic. They do not certify the Python implementation, the accuracy of numerical inversion or the observed benchmark maxima.
