module
public import Spectral.Distances
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace
namespace Spectral
variable {κ ε : ℝ} {n k : ℕ}

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
structure MatrixInput (κ : ℝ) (n : ℕ) where
  positive : 0 < n
  B : Matrix (Fin n) (Fin n) ℝ
  symmetric : B.IsHermitian
  bounds : spectrum ℝ B ⊆ Set.Icc 1 κ

def matrixPair (B : Matrix (Fin n) (Fin n) ℝ) (z : Vec n) :=
  (⟪z, z⟫, ⟪z, B.toEuclideanLin z⟫)

def MatrixInput.input (A : MatrixInput κ n) : Input κ n where
  positive := A.positive
  node := A.symmetric.eigenvalues
  bounds i := A.bounds (A.symmetric.eigenvalues_mem_spectrum_real i)

def Input.diag (μ : Input κ n) : MatrixInput κ n where
  positive := μ.positive
  B := diagonal μ.node
  symmetric := by simp [IsHermitian]
  bounds := by rw [spectrum_diagonal]; exact Set.range_subset_iff.mpr μ.bounds


theorem measurable_pair (B : Matrix (Fin n) (Fin n) ℝ) : Measurable (matrixPair B) :=
  (show Continuous (matrixPair B) by
    unfold matrixPair
    exact (continuous_id.inner continuous_id).prodMk
      (continuous_id.inner B.toEuclideanLin.continuous_of_finiteDimensional)).measurable

theorem MatrixInput.gaussian_joint (A : MatrixInput κ n) :
    (stdGaussian (Vec n)).map (matrixPair A.B) =
      A.input.rule.law.map (fun u => (A.input.rule.R u, A.input.rule.Q u)) := by
  let b := A.symmetric.eigenvectorBasis
  have he (i) : A.B.toEuclideanLin (b i) = A.input.node i • b i := by
    apply WithLp.ofLp_injective
    exact A.symmetric.mulVec_eigenvectorBasis i
  rw [← A.input.gaussian_joint, stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map (measurable_pair _) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, matrixPair, map_sum, map_smul, he,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]
  simp [mul_ite, sq, mul_assoc, mul_comm]

theorem Input.diag_joint (μ : Input κ n) :
    (stdGaussian (Vec n)).map (matrixPair μ.diag.B) =
      μ.rule.law.map (fun u => (μ.rule.R u, μ.rule.Q u)) := by
  rw [← μ.gaussian_joint, ← map_pi_eq_stdGaussian,
    Measure.map_map (measurable_pair _) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, matrixPair, PiLp.inner_apply]
  simp [Input.diag, toEuclideanLin, toLpLin_apply,
    mulVec, dotProduct, diagonal_apply, sq, mul_assoc, mul_comm]

def jointDist (kind : MetricKind) (P : Measure (ℝ × ℝ)) (ν : Rule κ n) : ℝ :=
  match kind with
  | .rect => ⨆ x, ⨆ y, |P.real {z | z.1 ≤ x ∧ z.2 ≤ y} - ν.rectCDF x y|
  | .proj => ⨆ a : ℝ, ⨆ b : ℝ, ⨆ t : ℝ,
      |P.real {z | a*z.1 + b*z.2 ≤ t} - ν.cdf (fun r q => a*r + b*q) t|

def MatrixInput.dist (A : MatrixInput κ n) (kind : MetricKind) (ν : Rule κ n) :=
  jointDist kind ((stdGaussian (Vec n)).map (matrixPair A.B)) ν

theorem jointDist_rule (kind : MetricKind) (ρ ν : Rule κ n) :
    jointDist kind (ρ.law.map (fun u => (ρ.R u, ρ.Q u))) ν = kind.dist ρ ν := by
  have hm := ρ.measurable_R.prodMk ρ.measurable_Q
  cases kind with
  | rect =>
    simp only [jointDist, MetricKind.dist, dRect, Rule.rectCDF]
    congr 1
    funext x
    congr 1
    funext y
    rw [Measure.real, Measure.map_apply hm (by
      exact (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_snd measurable_const))]
    rfl
  | proj =>
    simp only [jointDist, MetricKind.dist, dProj, dK, Rule.cdf]
    congr 1
    funext a
    congr 1
    funext b
    congr 1
    funext t
    rw [Measure.real, Measure.map_apply hm (measurableSet_le (by fun_prop) measurable_const)]
    rfl

theorem MatrixInput.dist_eq (A : MatrixInput κ n) (kind : MetricKind) (ν : Rule κ n) :
    A.dist kind ν = kind.dist A.input.rule ν := by
  rw [MatrixInput.dist, A.gaussian_joint, jointDist_rule]

theorem Input.diag_dist (μ : Input κ n) (kind : MetricKind) (ν : Rule κ n) :
    μ.diag.dist kind ν = kind.dist μ.rule ν := by
  rw [MatrixInput.dist, μ.diag_joint, jointDist_rule]

def MatrixSufficient (kind : MetricKind) (κ ε : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ (n : ℕ) (A : MatrixInput κ n),
    ∃ ν : Rule κ n, ν.size ≤ k ∧ A.dist kind ν ≤ ε

theorem matrixSufficient_iff {kind : MetricKind} :
    MatrixSufficient kind κ ε k ↔ Sufficient kind κ ε k := by
  constructor
  · rintro ⟨hk,h⟩
    refine ⟨hk, fun n μ => ?_⟩
    obtain ⟨ν,hν,he⟩ := h n μ.diag
    exact ⟨ν,hν, (μ.diag_dist kind ν) ▸ he⟩
  · rintro ⟨hk,h⟩
    refine ⟨hk, fun n A => ?_⟩
    obtain ⟨ν,hν,he⟩ := h n A.input
    exact ⟨ν,hν, by rwa [A.dist_eq]⟩

open Classical in
def matrixWorstBudget {kind : MetricKind} (h : ∃ k, MatrixSufficient kind κ ε k) :=
  Nat.find h

open Classical in
theorem matrixWorstBudget_eq {kind : MetricKind}
    (h : ∃ k, MatrixSufficient kind κ ε k) (h' : ∃ k, Sufficient kind κ ε k) :
    matrixWorstBudget h = worstBudget h' := by
  apply Nat.le_antisymm
  · exact Nat.find_min' h (matrixSufficient_iff.mpr (worstBudget_spec h').1)
  · exact (worstBudget_spec h').2 _ (matrixSufficient_iff.mp (Nat.find_spec h))

end Spectral
