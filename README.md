# Dimension-free spectral approximation of Gaussian quadratic forms

**Research draft · informal proofs · reproducible numerical experiments**

How many independent weighted chi-square terms suffice to approximate a Gaussian quadratic form, uniformly over all dimensions? For the approximation class below, our proposed answer is **logarithmically many in the inverse absolute error** in the worst case.

[Proof draft](docs/proof.md) · [Benchmark script](benchmarks/run.py) · [Reference results](benchmarks/reference.csv)

## Problem

For a standard Gaussian vector $Z$ and a symmetric matrix $B$ with spectrum in $[1,\kappa]$, let $R=Z^\top Z$ and $Q=Z^\top BZ$. Replace their joint law by

$$
(\tilde R,\tilde Q)=\left(\sum_{j=1}^k U_j,\ \sum_{j=1}^k \theta_j U_j\right),
\qquad U_j\sim\chi^2_{w_j}\ \text{independently}.
$$

Each node lies in $[1,\kappa]$. The degrees of freedom are positive real numbers with $\sum_j w_j=n$. Each input gets a single rule shared by **all** thresholds and projection directions.

## Main claims

1. If the weighted power sums match the original eigenvalue sums through degree $2q-2$, including degree zero, then every linear projection of the pair has CDF error bounded by $3(5/4)^{-q/8}$. This also bounds the lower-rectangle CDF error. The constants are independent of dimension, eigenvalue spacing and spectral ratio.
2. A positive Gaussian quadrature rule with at most $k$ nodes achieves this bound with $q=k$. The construction uses the full eigenvalue counting measure and does not require preserving either endpoint.
3. For fixed $\kappa>1$, there are inputs with $k+1$ eigenvalues for which **every** admissible $k$-term rule incurs at least exponentially small error, already in the marginal CDF of $Q$. Together the bounds give worst-case budget $\Theta_\kappa(\log(1/\varepsilon))$ as $\varepsilon\downarrow0$.

The claims concern absolute probability error. Relative accuracy in rare tails, eigensolver cost and floating-point stability require separate analysis. The input counts each eigenvalue once per multiplicity. Arbitrary positive input masses fall outside this statement. The proofs are open to review and no priority claim is made.

## Numerical check

The script downloads the six nonzero eigenvalue lists from the [Chen and Lumley data archive](https://github.com/T0ngChen/LargeQuadraticForm/tree/7b0518aaa123b0ef91d1e6e1d6a90e1b6d98eaf9/data), checks SHA-256 hashes, and compares each compressed rule with numerical inversion of the full list. Only the nonzero eigenspace contributes to the norm in this experiment.

| Terms | Largest absolute error on the projection grid, no endpoints fixed |
|---:|---:|
| 4 | 4.85e-5 |
| 6 | 5.93e-7 |
| 8 | 1.18e-8 |
| 10 | 3.06e-10 |
| 12 | 5.10e-12 |

The grid contains 24,062 evaluations of $Q-zR$ across six inputs. Each input uses 49 directions and 81 or 82 thresholds per direction. Grid maxima are empirical and can miss the true supremum. The reference calculation also has quadrature and rounding error.

Run from the repository root with Python 3.15 and the tested dependencies. Network access is needed on the first run.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r benchmarks/requirements.txt
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 .venv/bin/python benchmarks/run.py
.venv/bin/python benchmarks/summarize.py
```

The output column `p` counts the eigenvalues retained at **each** end. The remaining $k-2p$ nodes come from the interior counting measure. The last two summary columns report maximum relative upper-tail error at the [authors' Table 2 and Table 3 thresholds](https://github.com/T0ngChen/LargeQuadraticForm/blob/7b0518aaa123b0ef91d1e6e1d6a90e1b6d98eaf9/large_qf.r). We use shifted Laplace inversion for both full and compressed spectra. These columns measure compression error under a common evaluation method. For eight terms, keeping one eigenvalue at each end reduces the Table 3 maximum relative error from 2.69e-4 to 2.73e-5 while increasing the projection-grid maximum.

## Related work

- [Chen and Lumley (2019)](https://doi.org/10.1016/j.csda.2019.05.002) provide the large quadratic-form benchmarks.
- [Furman, Hackmann and Kuznetsov](https://www.sciencedirect.com/science/article/pii/S0167668719303993) study gamma convolutions and transform approximation. Our target is uniform CDF error over a family of inputs.
- [Ma, Wu and Yang](https://arxiv.org/abs/2404.08913) study approximation complexity for Gaussian mixtures. Here the approximating law is a sum of independent variables.
