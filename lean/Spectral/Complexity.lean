module
public import Spectral.ProjectionBound
public import Spectral.Quadrature
public import Spectral.LowerBound

@[expose] public noncomputable section
open Real MeasureTheory
namespace Spectral

variable {κ ε : ℝ} {k : ℕ} {m : MetricKind}

def LogBudget (κ C δ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ m : MetricKind,
      ∃ h : ∃ k, Sufficient m κ ε k,
        c * log (1 / ε) ≤ worstBudget h ∧ (worstBudget h : ℝ) ≤ C * log (1 / ε)

private def rate (κ : ℝ) :=
  24 + log (lowerB κ) + 2 * |log (lowerH κ / (8 * exp 1))|

private theorem necessary (hκ : 1 < κ) (he : 0 < ε) (hs : Sufficient m κ ε k) :
    log (1 / ε) ≤ rate κ * k := by
  obtain ⟨μ, hl⟩ := worst_lower_bound hκ hs.1
  obtain ⟨ν, ha, hu⟩ := hs.2 _ μ
  have hd : dQ μ.rule ν ≤ m.dist μ.rule ν := by
    cases m
    · exact dQ_le_dRect _ _
    · exact dQ_le_dProj _ _
  have hb : 1 < lowerB κ := by unfold lowerB; linarith
  have hb' : 0 < lowerB κ := by linarith
  have ha' := lowerH_pos hκ
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hs.1
  have hk' := hs.1
  have ht := (hl ν ha).trans (hd.trans hu)
  unfold lowerError at ht
  have H := Real.log_le_log (by positivity) ht
  rw [log_div (by positivity) (by positivity), log_pow, log_mul (by positivity)
    (by positivity), log_rpow hb'] at H
  rw [log_div one_ne_zero he.ne', log_one]
  push_cast at H
  unfold rate
  nlinarith [log_le_sub_one_of_pos (show 0 < 24 * (k : ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr hk) (log_pos hb).le,
    mul_le_mul_of_nonneg_left (neg_le_abs (log (lowerH κ / (8 * exp 1)))) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

def slope := (log 3 + 1) * 8 / log (5/4)

private theorem chooseOrder (he : 0 < ε) (hl : 1 ≤ log (1 / ε)) :
    ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ) ≤ (slope + 3) * log (1 / ε) ∧
      3 * exp (-(q : ℝ) * log (5/4) / 8) ≤ ε := by
  have hp := log_pos (show (1 : ℝ) < 5/4 by norm_num)
  have ht := log_pos (show (1 : ℝ) < 3 by norm_num)
  have hs : 0 < slope := by unfold slope; positivity
  let x := slope * log (1 / ε)
  have hx : 0 < x := mul_pos hs (by linarith)
  refine ⟨⌈x⌉₊ + 2, by omega, ?_, ?_⟩
  · push_cast
    have hu := Nat.ceil_lt_add_one hx.le
    unfold x at *
    linarith
  · apply (log_le_log_iff (by positivity) he).mp
    rw [log_mul (by norm_num) (by positivity), log_exp]
    have hg : slope * log (1 / ε) ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    unfold slope at hg
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hg
    rw [log_div one_ne_zero he.ne', log_one] at hg hl
    push_cast
    nlinarith

private theorem upper {n q : ℕ} (μ : Input κ n) (ν : Rule κ n)
    (hq : 2 ≤ q) (hm : Matches μ ν (2*q-2)) (m : MetricKind) :
    m.dist μ.rule ν ≤ 3 * exp (-(q : ℝ) * log (5/4) / 8) := by
  cases m
  · exact (rectangleBound μ ν hq hm).trans (min_le_right _ _)
  · exact (projectionBound μ ν hq hm).trans (min_le_right _ _)

theorem logBudget (hκ : 1 < κ) : LogBudget κ (slope + 3) (exp (-1)) := by
  have hb := log_pos (show 1 < lowerB κ by unfold lowerB; linarith)
  have hr : 0 < rate κ := by unfold rate; positivity
  have hs : 0 < slope := by
    have := log_pos (show (1 : ℝ) < 5/4 by norm_num)
    have := log_pos (show (1 : ℝ) < 3 by norm_num)
    unfold slope
    positivity
  refine ⟨(rate κ)⁻¹, by positivity, by positivity, exp_pos _, ?_⟩
  intro ε he hd m
  have hl : 1 ≤ log (1 / ε) := by
    rw [log_div one_ne_zero he.ne', log_one]
    linarith [(log_le_iff_le_exp he).mpr hd]
  obtain ⟨q,hq,hc,hu⟩ := chooseOrder he hl
  have h : Sufficient m κ ε q := by
    refine ⟨by omega, fun n μ => ?_⟩
    obtain ⟨ν,ha,hm⟩ := exists_quadrature (k := q) μ (by omega)
    exact ⟨ν, ha, (upper μ ν hq (fun j hj => hm j (by omega)) m).trans hu⟩
  have hex : ∃ k, Sufficient m κ ε k := ⟨q,h⟩
  obtain ⟨hw,hmin⟩ := worstBudget_spec hex
  exact ⟨hex, (inv_mul_le_iff₀ hr).mpr (necessary hκ he hw),
    (Nat.cast_le.mpr (hmin q h)).trans hc⟩

theorem fixedBudget {n : ℕ} (μ : Input κ n) (m : MetricKind) (he : 0 ≤ ε) :
    ∃ ν : Rule κ n, Admissible μ ν n ∧ m.dist μ.rule ν ≤ ε := by
  refine ⟨μ.rule, le_rfl, ?_⟩
  cases m <;> simpa [MetricKind.dist, dRect, dProj, dK] using he

#print axioms logBudget

private theorem unitMoment {n : ℕ} (ρ : Rule 1 n) (j : ℕ) :
    ρ.moment j = n := by
  have ho : ∀ i, ρ.node i = 1 := fun i => le_antisymm (ρ.bounds i).2 (ρ.bounds i).1
  simpa [Rule.moment, Rule.sum, ho] using ρ.total

theorem unitBudget (m : MetricKind) (he : 0 ≤ ε) : Sufficient m 1 ε 1 := by
  refine ⟨by norm_num, fun n μ => ?_⟩
  obtain ⟨ν,ha,_⟩ := exists_quadrature (k := 1) μ (by norm_num)
  refine ⟨ν,ha, le_trans ?_ he⟩
  by_contra! hp
  obtain ⟨δ,hd,ht⟩ := exists_between (lt_min hp (exp_pos (-1)))
  have hl : 1 ≤ log (1 / δ) := by
    rw [log_div one_ne_zero hd.ne', log_one]
    linarith [(log_le_iff_le_exp hd).mpr (lt_min_iff.mp ht).2.le]
  obtain ⟨q,hq,_,hu⟩ := chooseOrder hd hl
  exact (lt_min_iff.mp ht).1.not_ge ((upper μ ν hq
    (fun j _ => (unitMoment _ j).trans (unitMoment _ j).symm) m).trans hu)

#print axioms fixedBudget
#print axioms unitBudget
end Spectral
