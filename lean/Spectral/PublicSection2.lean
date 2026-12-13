module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Spectral.Distances

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Spectral
variable {κ : ℝ} {n d : ℕ} (ρ ν : Rule κ n)

def Y (z : ℝ) (r q : ℝ) := q - z * r

theorem centered_sum (z : ℝ) :
    ρ.sum (fun x => (x-z)^2) =
    ρ.moment 2 - 2*z * ρ.moment 1 + z^2 * ρ.moment 0 := by
  unfold Rule.moment Rule.sum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem centered_zero_iff (z : ℝ) :
    ρ.sum (fun x => (x-z)^2) = 0 ↔ ∀ i, ρ.node i = z := by
  unfold Rule.sum
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ρ.positive i).le (sq_nonneg _))]
  simp [fun i => (ρ.positive i).ne', sub_eq_zero]

variable {ν} {μ : Input κ n}

theorem Matches.constant_iff (h : Matches μ ν d) (hd : 2 ≤ d) (z : ℝ) :
    (∀ i, μ.node i = z) ↔ ∀ i, ν.node i = z := by
  change (∀ i, μ.rule.node i = z) ↔ _
  rw [← centered_zero_iff, ← centered_zero_iff, centered_sum, centered_sum,
    h 2 hd, h 1 (by omega), h 0 (by omega)]

private theorem linear_no_atom {l : ℕ} (w m : Fin l → ℝ) (hm : ∀ i, 0 < m i)
    (i : Fin l) (hi : w i ≠ 0) (t : ℝ) :
    (Measure.pi fun j => gammaMeasure (m j) (1/2)) {u | ∑ j, w j * u j = t} = 0 := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ l =>
    let P := fun j => gammaMeasure (m j) (1/2)
    let _ : ∀ j, IsProbabilityMeasure (P j) :=
      fun j => isProbabilityMeasure_gammaMeasure (hm j) (by norm_num)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+1) => ℝ) i
    have he := (measurePreserving_piFinSuccAbove P i).symm
    let S := {u : Fin (l+1) → ℝ | ∑ j, w j * u j = t}
    have hs : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
    change Measure.pi P S = 0
    rw [← he.map_eq, Measure.map_apply e.symm.measurable hs,
      Measure.prod_apply_symm (e.symm.measurable hs)]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    refine ae_of_all _ fun v => ?_
    apply measure_mono_null (t := {(t - ∑ j, w (i.succAbove j) * v j) / w i})
    · intro x hx
      change (∑ j, w j * (e.symm (x,v)) j) = t at hx
      rw [i.sum_univ_succAbove] at hx
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hx
      rw [mem_singleton_iff, eq_div_iff hi, mul_comm]
      exact eq_sub_of_add_eq hx
    · exact (withDensity_absolutelyContinuous _ _) (measure_singleton _)

theorem Y_no_atom (z : ℝ) (h : ¬ ∀ i, ρ.node i = z) (t : ℝ) :
    ρ.law {u | Y z (ρ.R u) (ρ.Q u) = t} = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  have he (u : Fin ρ.size → ℝ) :
      Y z (ρ.R u) (ρ.Q u) = ∑ j, (ρ.node j - z) * u j := by
    simp [Y, Rule.R, Rule.Q, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [he]
  exact linear_no_atom (fun j => ρ.node j - z) (fun j => ρ.mass j / 2)
    (fun j => half_pos (ρ.positive j)) i (sub_ne_zero.mpr hi) t

def Nonconstant (μ : Input κ n) := ¬ ∃ z, ∀ i, μ.node i = z

theorem Matches.both_no_atom (h : Matches μ ν d) (hd : 2 ≤ d) (hm : Nonconstant μ)
    (z t : ℝ) :
    μ.rule.law {u | Y z (μ.rule.R u) (μ.rule.Q u) = t} = 0 ∧
    ν.law {u | Y z (ν.R u) (ν.Q u) = t} = 0 := by
  have hx : ¬ ∀ i, μ.node i = z := fun hz => hm ⟨z,hz⟩
  exact ⟨Y_no_atom μ.rule z hx t, Y_no_atom ν z (mt (h.constant_iff hd z).mpr hx) t⟩

theorem cdf_neg_scale (z c t : ℝ) (hc : c < 0) (hz : ¬ ∀ i, ρ.node i = z) :
    ρ.cdf (fun r q => c * Y z r q) t = 1 - ρ.cdf (Y z) (t/c) := by
  have hm : MeasurableSet {u | Y z (ρ.R u) (ρ.Q u) ≤ t/c} :=
    measurableSet_le (by unfold Y; fun_prop) measurable_const
  unfold Rule.cdf
  rw [← probReal_univ (μ := ρ.law), ← measureReal_compl hm]
  apply measureReal_congr
  have he : ∀ᵐ u ∂ρ.law, Y z (ρ.R u) (ρ.Q u) ≠ t/c := by
    rw [ae_iff]
    simpa using Y_no_atom ρ z hz (t/c)
  filter_upwards [he] with u hu
  simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [mul_comm, ← div_le_iff_of_neg hc, le_iff_lt_or_eq]
  exact or_iff_left (Ne.symm hu)

theorem Matches.dK_scale_Y (h : Matches μ ν d) (hd : 2 ≤ d) (hm : Nonconstant μ)
    (z c : ℝ) (hc : c ≠ 0) :
    dK μ.rule ν (fun r q => c * Y z r q) = dK μ.rule ν (Y z) := by
  have hx : ¬ ∀ i, μ.node i = z := fun hz => hm ⟨z,hz⟩
  have he (t : ℝ) :
      |μ.rule.cdf (fun r q => c * Y z r q) t - ν.cdf (fun r q => c * Y z r q) t| =
      |μ.rule.cdf (Y z) (t/c) - ν.cdf (Y z) (t/c)| := by
    rcases lt_or_gt_of_ne hc with hn | hp
    · rw [cdf_neg_scale μ.rule z c t hn hx,
        cdf_neg_scale ν z c t hn (mt (h.constant_iff hd z).mpr hx),
        sub_sub_sub_cancel_left, abs_sub_comm]
    · simp only [Rule.cdf, ← le_div_iff₀' hp]
  apply le_antisymm
  · refine ciSup_le fun t => (he t).le.trans (cdf_gap_le_dK _ _ _ _)
  · refine ciSup_le fun t => ?_
    have hh := cdf_gap_le_dK μ.rule ν (fun r q => c * Y z r q) (t*c)
    rw [he, mul_div_cancel_right₀ _ hc] at hh
    exact hh

theorem Matches.dK_projection (h : Matches μ ν d) (hd : 2 ≤ d) (hm : Nonconstant μ)
    (a b : ℝ) (hb : b ≠ 0) :
    dK μ.rule ν (fun r q => a*r + b*q) = dK μ.rule ν (Y (-a/b)) := by
  rw [← h.dK_scale_Y hd hm (-a/b) b hb]
  congr 1
  funext r q
  unfold Y
  field_simp
  ring

variable (ν)

theorem radial_exact (hn : 0 < n) (a : ℝ) :
    ρ.law.map (fun u => a * ρ.R u) = ν.law.map (fun u => a * ν.R u) := by
  have he := congrArg (Measure.map (fun r => a*r)) ((ρ.law_R hn).trans (ν.law_R hn).symm)
  rw [Measure.map_map (by fun_prop) ρ.measurable_R,
    Measure.map_map (by fun_prop) ν.measurable_R] at he
  exact he

theorem radial_dK (hn : 0 < n) (a : ℝ) :
    dK ρ ν (fun r _ => a*r) = 0 := by
  have he (t : ℝ) : ρ.cdf (fun r _ => a*r) t = ν.cdf (fun r _ => a*r) t := by
    have h := congrArg (fun P : Measure ℝ => P (Iic t)) (radial_exact ρ ν hn a)
    simp only [Measure.map_apply (by fun_prop : Measurable (fun u => a * ρ.R u)) measurableSet_Iic,
      Measure.map_apply (by fun_prop : Measurable (fun u => a * ν.R u)) measurableSet_Iic] at h
    exact congrArg ENNReal.toReal h
  simp [dK, he]

theorem constant_joint (hn : 0 < n) (z : ℝ) (hz : ∀ i, ρ.node i = z) :
    ρ.law.map (fun u => (ρ.R u, ρ.Q u)) =
    (gammaMeasure ((n:ℝ)/2) (1/2)).map (fun r => (r,z*r)) := by
  rw [← ρ.law_R hn, Measure.map_map (by fun_prop) ρ.measurable_R]
  simp [Function.comp_def, Rule.Q, hz, Rule.R, Finset.mul_sum]

variable {ν}
theorem Matches.constant_exact (h : Matches μ ν d) (hd : 2 ≤ d)
    (z : ℝ) (hz : ∀ i, μ.node i = z) :
    μ.rule.law.map (fun u => (μ.rule.R u, μ.rule.Q u)) =
    ν.law.map (fun u => (ν.R u, ν.Q u)) :=
  (constant_joint μ.rule μ.positive z hz).trans
    (constant_joint ν μ.positive z ((h.constant_iff hd z).mp hz)).symm

private theorem real_no_atoms (P : Measure ℝ) [IsFiniteMeasure P]
    (hp : ∀ t, P {t} = 0) : NoAtoms P := by
  constructor
  intro S hs
  let Q := P.restrict S
  have hQ : Q ≠ 0 := by
    intro h
    have h' := congrArg (fun M : Measure ℝ => M univ) h
    simp [Q, hs.measure_ne_zero] at h'
  let C := fun q : ℚ => P (Iic (q:ℝ) ∩ S) ≠ 0
  have hc (q : ℚ) : ∀ᵐ x ∂Q, x ≤ (q:ℝ) ↔ C q := by
    by_cases h : C q
    · simp only [h, iff_true]
      have he := (hs.measure_eq_zero_or_eq (inter_subset_right (s := Iic (q:ℝ)))).resolve_left h
      rw [ae_iff]
      change Q (Iic (q:ℝ))ᶜ = 0
      rw [measure_compl measurableSet_Iic (measure_ne_top _ _)]
      simp [Q, Measure.restrict_apply measurableSet_Iic, he]
    · simp only [h, iff_false]
      rw [ae_iff]
      simp only [not_not]
      change Q (Iic (q:ℝ)) = 0
      rw [show Q = P.restrict S from rfl, Measure.restrict_apply measurableSet_Iic]
      exact not_ne_iff.mp h
  have ha := ae_all_iff.mpr hc
  let _ : NeZero Q := ⟨hQ⟩
  obtain ⟨x,hx⟩ := ha.exists
  have hne : ∀ᵐ y ∂Q, y ≠ x := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_mono_null (subset_refl _) (by
      change Q {x} = 0
      exact (Measure.restrict_le_self (μ := P) (s := S) _).trans_eq (hp x) |>.antisymm bot_le)
  obtain ⟨y,hy,hn⟩ := (ha.and hne).exists
  rcases hn.lt_or_gt with h | h
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact hq'.not_ge ((hx q).mpr ((hy q).mp hq.le))
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact hq'.not_ge ((hy q).mpr ((hx q).mp hq.le))

theorem Matches.Y_noAtoms {κ : ℝ} {n d : ℕ} {μ : Input κ n} {ν : Rule κ n}
    (h : Matches μ ν d) (hd : 2 ≤ d) (hm : Nonconstant μ) (z : ℝ) :
    NoAtoms (μ.rule.law.map (fun u => Y z (μ.rule.R u) (μ.rule.Q u))) ∧
    NoAtoms (ν.law.map (fun u => Y z (ν.R u) (ν.Q u))) := by
  constructor
  · apply real_no_atoms
    intro t
    rw [Measure.map_apply (by unfold Y; fun_prop) (measurableSet_singleton _)]
    exact (h.both_no_atom hd hm z t).1
  · apply real_no_atoms
    intro t
    rw [Measure.map_apply (by unfold Y; fun_prop) (measurableSet_singleton _)]
    exact (h.both_no_atom hd hm z t).2

end Spectral
#print axioms Spectral.Matches.both_no_atom
#print axioms Spectral.Matches.dK_scale_Y
#print axioms Spectral.Matches.dK_projection
#print axioms Spectral.radial_exact
#print axioms Spectral.radial_dK
#print axioms Spectral.Matches.constant_exact
#print axioms Spectral.Matches.Y_noAtoms
