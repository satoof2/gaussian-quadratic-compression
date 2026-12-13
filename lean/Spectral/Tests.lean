module

public import Spectral.Model

@[expose] public noncomputable section
namespace Spectral

variable {κ : ℝ} {n : ℕ}

theorem moment_zero (ρ : Rule κ n) : ρ.moment 0 = n := by
  simpa [Rule.moment, Rule.sum] using ρ.total

open Classical in
theorem sum_merged (ρ : Rule κ n) (f : ℝ → ℝ) :
    ρ.sum f = ∑ x ∈ Finset.univ.image ρ.node,
      (∑ i with ρ.node i = x, ρ.mass i) * f x := by
  unfold Rule.sum
  rw [← Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem ρ.node)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

def singleton (μ : Input κ n) (x : ℝ) (hx : x ∈ Set.Icc 1 κ) : Rule κ n where
  size := 1
  node _ := x
  mass _ := n
  bounds _ := hx
  positive _ := Nat.cast_pos.mpr μ.positive
  total := by simp

theorem singleton_matches (μ : Input κ n) (x : ℝ) (hx : x ∈ Set.Icc 1 κ)
    (h : ∀ i, μ.node i = x) (d : ℕ) :
    Admissible μ (singleton μ x hx) 1 ∧ Matches μ (singleton μ x hx) d := by
  refine ⟨le_refl _, fun j _ => ?_⟩
  change (∑ i : Fin n, (1 : ℝ) * μ.node i ^ j) =
    ∑ _ : Fin 1, (n : ℝ) * x ^ j
  simp [h]

#print axioms moment_zero
#print axioms sum_merged
#print axioms singleton_matches
#print axioms worstBudget_spec

end Spectral
#print axioms Spectral.sufficient_proj_of_uniform
