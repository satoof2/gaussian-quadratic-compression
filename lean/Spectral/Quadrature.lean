module

public import Spectral.Model
import Mathlib.Analysis.InnerProductSpace.Spectrum

open scoped RealInnerProductSpace
open Module
noncomputable section
namespace Spectral
variable {κ : ℝ} {n k : ℕ}

private theorem packRule (μ : Input κ n) {d : ℕ} (hd : d ≤ k)
    (x w : Fin d → ℝ) (hx : ∀ i, x i ∈ Set.Icc 1 κ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ j ≤ 2 * k - 1, μ.rule.moment j = ∑ i, w i * x i ^ j) :
    ∃ ν : Rule κ n, Admissible μ ν k ∧ Matches μ ν (2 * k - 1) := by
  classical
  let S := {i : Fin d // w i ≠ 0}
  let e := (Fintype.equivFin S).symm
  have hsum (f : Fin d → ℝ) :
      ∑ i, w (e i) * f (e i) = ∑ i, w i * f i := by
    rw [e.sum_comp (fun i : S => w i * f i)]
    have hz : (∑ i : {i : Fin d // ¬ w i ≠ 0}, w i * f i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [not_not.mp i.property, zero_mul]
    have h := Fintype.sum_subtype_add_sum_subtype (fun i => w i ≠ 0) (fun i => w i * f i)
    rw [hz, add_zero] at h
    exact h
  have ht := (hsum (fun i => x i ^ 0)).trans (hm 0 (Nat.zero_le _)).symm
  refine ⟨⟨Fintype.card S, (fun i => x (e i)), (fun i => w (e i)), fun i => hx _, fun i =>
    lt_of_le_of_ne (hw _) (e i).property.symm, ?_⟩, ?_, ?_⟩
  · have h0 : μ.rule.moment 0 = (n : ℝ) := by
      change (∑ i : Fin n, (1 : ℝ) * μ.node i ^ 0) = _
      simp
    simpa [h0] using ht
  · change Fintype.card S ≤ k
    exact (Fintype.card_subtype_le _).trans (by simpa using hd)
  · intro j hj
    exact (hm j hj).trans (hsum (fun i => x i ^ j)).symm

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def diag (x : Fin n → ℝ) : Vec n →ₗ[ℝ] Vec n where
  toFun u := WithLp.toLp 2 (fun i => x i * u i)
  map_add' u v := by ext i; simp [mul_add]
  map_smul' a u := by ext i; simp; ring

private theorem dot (u v : Vec n) :
    ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem diag_sym (x : Fin n → ℝ) (u v : Vec n) :
    ⟪diag x u, v⟫ = ⟪u, diag x v⟫ := by
  rw [dot, dot]
  apply Finset.sum_congr rfl
  intro i _
  change x i * u i * v i = u i * (x i * v i)
  ring

private theorem spectral_rule (μ : Input κ n) (hk : 0 < k)
    (spectral : ∀ (V : Submodule ℝ (Vec n)) (T : V →ₗ[ℝ] V), T.IsSymmetric →
      ∃ (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) (x : Fin (finrank ℝ V) → ℝ),
        ∀ i, T (b i) = x i • b i) :
    ∃ ν : Rule κ n, Admissible μ ν k ∧ Matches μ ν (2 * k - 1) := by
  classical
  let p : ℕ → Vec n := fun j => WithLp.toLp 2 fun i => μ.node i ^ j
  -- Repeated nodes automatically give identical coordinates throughout this span.
  let V := Submodule.span ℝ (Set.range fun j : Fin k => p j)
  have hd : finrank ℝ V ≤ k := by
    simpa [Set.finrank, V] using (finrank_range_le_card (R := ℝ) (fun j : Fin k => p j))
  let P := V.orthogonalProjectionOnto
  let T : V →ₗ[ℝ] V := P.toLinearMap.comp ((diag μ.node).comp V.subtype)
  have hT (u v : V) : ⟪T u, v⟫ = ⟪diag μ.node u, (v : Vec n)⟫ :=
    V.inner_orthogonalProjectionOnto_eq_of_mem_right v _
  have hs : T.IsSymmetric := by
    intro u v
    rw [hT, diag_sym]
    exact (V.inner_orthogonalProjectionOnto_eq_of_mem_left u _).symm
  obtain ⟨b, x, he⟩ := spectral V T hs
  have hx (i) : x i ∈ Set.Icc 1 κ := by
    let u : Vec n := b i
    have hu : ⟪u, u⟫ = 1 := by
      change ⟪b i, b i⟫ = 1
      rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
    have hv : ⟪diag μ.node u, u⟫ = x i := by
      erw [← hT (b i) (b i), he, real_inner_smul_left (b i) (b i) (x i), real_inner_self_eq_norm_sq,
        b.norm_eq_one, one_pow, mul_one]
    rw [dot] at hu hv
    constructor
    · rw [← hv, ← hu]
      apply Finset.sum_le_sum
      intro j _
      change u j * u j ≤ μ.node j * u j * u j
      nlinarith [mul_nonneg (sub_nonneg.mpr (μ.bounds j).1) (sq_nonneg (u j))]
    · rw [← hv]
      conv_rhs => rw [← mul_one κ, ← hu, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      change μ.node j * u j * u j ≤ κ * (u j * u j)
      nlinarith [mul_nonneg (sub_nonneg.mpr (μ.bounds j).2) (sq_nonneg (u j))]
  have hp (j : ℕ) (hj : j < k) : (P (p j) : Vec n) = p j := by
    have hm : p j ∈ V := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    exact congrArg Subtype.val (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨p j, hm⟩)
  -- The final step may reach degree k because only the previous power must lie in V.
  have hc (i) (j : ℕ) (hj : j ≤ k) :
      ⟪P (p j), b i⟫ = ⟪P (p 0), b i⟫ * x i ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step : P (p (j+1)) = T (P (p j)) := by
        change _ = P (diag μ.node (P (p j)))
        rw [hp j hj]
        congr 1
        ext l
        change μ.node l ^ (j+1) = μ.node l * μ.node l ^ j
        rw [pow_succ, mul_comm]
      erw [step, hs _ _, he, real_inner_smul_right (P (p j)) (b i) (x i), ih (by omega), pow_succ]
      ring
  refine packRule μ hd x (fun i => ⟪P (p 0), b i⟫ ^ 2) hx (fun i => sq_nonneg _) ?_
  intro j hj
  let a := j / 2
  let c := j - a
  have ha : a < k := by unfold a; omega
  have hca : c ≤ k := by unfold c a; omega
  have hj' : j = a + c := by unfold c a; omega
  have h : μ.rule.moment j = ⟪P (p a), P (p c)⟫ := by
    rw [show ⟪P (p a), P (p c)⟫ = ⟪(P (p a) : Vec n), p c⟫ from
      V.inner_orthogonalProjectionOnto_eq_of_mem_left _ _, hp a ha, dot]
    unfold Rule.moment Rule.sum
    apply Finset.sum_congr rfl
    intro l _
    change 1 * μ.node l ^ j = μ.node l ^ a * μ.node l ^ c
    rw [one_mul, ← pow_add, ← hj']
  rw [h, ← b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  erw [← real_inner_comm (b i) (P (p c)), hc i a ha.le, hc i c hca, hj', pow_add]
  ring

/-- Positive Gaussian quadrature via compression of the diagonal node operator. -/
public theorem exists_quadrature (μ : Input κ n) (hk : 0 < k) :
    ∃ ν : Rule κ n, Admissible μ ν k ∧ Matches μ ν (2 * k - 1) := by
  apply spectral_rule μ hk
  intro V T hs
  exact ⟨hs.eigenvectorBasis rfl, hs.eigenvalues rfl, hs.apply_eigenvectorBasis rfl⟩

end Spectral
#print axioms Spectral.exists_quadrature
