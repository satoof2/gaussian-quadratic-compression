module
public import Spectral.ProjectionBound
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public noncomputable section
open MeasureTheory Real Finset
namespace Spectral.Q16
open Moment Projection
variable {κ : ℝ} {n q : ℕ}

def A (q : ℕ) : ℝ := q * log (5/4) / 2
def B (q : ℕ) : ℝ := 20 * A q * (5/16:ℝ)^((q:ℝ)/2)
def ratio : ℝ := 17/16 * √(5/16) * (5/4:ℝ)^(1/8:ℝ)

theorem lambda_lt : log (5/4) < 0.224 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.224) 4)
  norm_num [sum_range_succ, Nat.factorial]

theorem ratio_lt : ratio < 1 := by
  have hs : √(5/16:ℝ) ≤ 3/5 := by rw [sqrt_le_iff]; norm_num
  have hp : (5/4:ℝ)^(1/8:ℝ) ≤ 5/4 := rpow_le_self_of_one_le (by norm_num) (by norm_num)
  unfold ratio
  calc
    _ ≤ 17/16 * (3/5:ℝ) * (5/4) := by gcongr
    _ < 1 := by norm_num

theorem step (hq : 16 ≤ q) :
    B (q+1) ≤ B q * ratio ∧
    B (q+1) * exp (A (q+1)/4) ≤ B q * exp (A q/4) * ratio := by
  have hl := log_pos (by norm_num : (1:ℝ) < 5/4)
  have ht : (16:ℝ) ≤ q := by exact_mod_cast hq
  have h : B (q+1) ≤ B q * (17/16 * √(5/16)) := by
    unfold B A
    rw [Nat.cast_succ, add_div, rpow_add (by norm_num : (0:ℝ) < 5/16), sqrt_eq_rpow]
    have e : (q:ℝ)+1 ≤ q*(17/16:ℝ) := by linarith
    calc
      _ ≤ 20 * ((q*(17/16:ℝ))*log (5/4)/2) *
          ((5/16:ℝ)^((q:ℝ)/2) * (5/16:ℝ)^(1/2:ℝ)) := by gcongr
      _ = _ := by ring
  constructor
  · refine h.trans (mul_le_mul_of_nonneg_left ?_ (by unfold B A; positivity))
    exact le_mul_of_one_le_right (by positivity) (one_le_rpow (by norm_num) (by norm_num))
  · rw [show A (q+1)/4 = A q/4 + log (5/4)*(1/8) by unfold A; push_cast; ring,
      exp_add, ← rpow_def_of_pos (by norm_num : (0:ℝ) < 5/4)]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (by unfold ratio; exact le_of_eq (by ring))

theorem bounds (hq : 16 ≤ q) : B q < 0.0033 ∧ B q * exp (A q/4) < 0.006 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h : B 16 < 0.0033 := by
      unfold B A
      rw [show ((16:ℕ):ℝ)/2 = ((8:ℕ):ℝ) by norm_num, rpow_natCast]
      push_cast
      linarith [lambda_lt]
    refine ⟨h, ?_⟩
    rw [show A 16/4 = (2:ℕ) * log (5/4) by unfold A; push_cast; ring,
      exp_nat_mul, exp_log (by norm_num)]
    linarith
  | succ k hk ih =>
    have hl := log_pos (by norm_num : (1:ℝ) < 5/4)
    have hb : 0 ≤ B k := by unfold B A; positivity
    exact ⟨(step hk).1.trans_lt ((mul_le_of_le_one_right hb ratio_lt.le).trans_lt ih.1),
      (step hk).2.trans_lt ((mul_le_of_le_one_right (by positivity) ratio_lt.le).trans_lt ih.2)⟩

def C : ℝ := 0.006/256 + (5/2)*(1 + exp (0.0033/16))

theorem coefficient : C / π < 3 := by
  have h : exp (0.0033/16) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      ((div_le_iff₀ (by norm_num)).mpr (by norm_num))
  rw [div_lt_iff₀ pi_pos]
  unfold C
  linarith [pi_gt_three]

theorem input16 (x : Fin n → ℝ) (hq : 16 ≤ q)
    (hx : (∑ i, log (1+x i^2)) = q * log (5/4) / 2) :
    41/100 ≤ (∑ i, fraction (x i)) / 2 := by
  have aux (s : Finset (Fin n)) :
      1 - exp (-(∑ i ∈ s, log (1+x i^2))) ≤ ∑ i ∈ s, fraction (x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, neg_add, exp_add, exp_neg, exp_log (by positivity)]
      have e : (1+x i^2)⁻¹ = 1 - fraction (x i) := by
        unfold fraction
        field_simp
        ring
      have hp : 0 ≤ fraction (x i) := by unfold fraction; positivity
      have hs : exp (-(∑ j ∈ s, log (1+x j^2))) ≤ 1 := exp_le_one_iff.mpr
        (neg_nonpos.mpr (sum_nonneg fun j _ => log_nonneg (by simp [sq_nonneg])))
      rw [e]
      nlinarith
  have h := aux univ
  rw [hx, exp_neg] at h
  have he : (29/5) ≤ exp (q * log (5/4) / 2) := by
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < (29/5))]
    have ht := log_le_log (by norm_num : (0:ℝ) < (29/5)) (by norm_num : ((29/5):ℝ) ≤ (5/4)^8)
    rw [log_pow] at ht
    push_cast at ht
    have : (16:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [log_pos (by norm_num : (1:ℝ) < 5/4)]
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (29/5)) he,
    one_div (exp (q * log (5/4) / 2))]


variable (μ : Input κ n) (ν : Rule κ n)
open Set in
private theorem majorant16 {f : ℝ → ℝ} {c b : ℝ} {n : ℕ}
    (hp : ∀ t ∈ Ioo 0 b, 0 ≤ f t) (hb : 0 ≤ b) (hn : 0 < n)
    (hf : ∀ t ∈ Ioo 0 b, f t ≤ c * t^(n-1)) :
    (∫ t in (0 : ℝ)..b, f t) ≤ c * b^n / n := by
  rw [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  refine (integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioo hp)
    (show IntegrableOn (fun t : ℝ => c * t^(n-1)) (Ioo 0 b) volume from
      ((continuous_const (y := c)).mul (continuous_id'.pow (n-1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo hf)).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_const_mul, integral_pow, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn,
    zero_pow hn.ne', sub_zero, mul_div_assoc]

open Set in
theorem endpoint16 (a b M : ℝ) {r : ℕ} (hr : 0 < r)
    (hd : ∀ s ∈ Set.Ioc (0:ℝ) 1, s * ‖slope μ.rule a b s - slope ν a b s‖ ≤ M * s^(2*r)) :
    ‖logPhi μ.rule a b 1 - logPhi ν a b 1‖ ≤ M / (2*r) := by
  let F := fun t => logPhi μ.rule a b t - logPhi ν a b t
  have df (s : ℝ) := (hasSlope μ.rule a b s).sub (hasSlope ν a b s)
  have hn : 0 < 2*r := by omega
  have hb (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ‖deriv F s‖ ≤ M * s^(2*r-1) := by
    rw [show deriv F s = _ from (df s).deriv]
    apply le_of_mul_le_mul_left _ hs.1
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn]
    exact hd s ⟨hs.1, hs.2.le⟩
  have hi : IntervalIntegrable (deriv F) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hg : IntegrableOn (fun t : ℝ => M * t^(2*r-1)) (Ioo 0 1) volume :=
      ((continuous_const (y := M)).mul (continuous_id'.pow (2*r-1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact Integrable.mono' hg (measurable_deriv F).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo hb)
  have he : (∫ t in (0:ℝ)..1, deriv F t) = F 1 - F 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (df t).differentiableAt) hi
  have h := (intervalIntegral.norm_integral_le_integral_norm (f := deriv F)
    (μ := volume) zero_le_one).trans (majorant16 (fun t _ => norm_nonneg _) zero_le_one hn hb)
  rw [he, show F 0 = 0 by simp [F, logPhi, avg, den], sub_zero, one_pow, mul_one] at h
  push_cast at h
  exact h

theorem combined16 (hq : 16 ≤ q) (hm : Matches μ ν (2*q-2)) (a b : ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, x i = a*μ.node i+b)
    (he : energy x = q * log (5/4) / 2) :
    IntegrableOn (gap μ.rule ν a b) (Set.Ioi 1) volume ∧
    (∫ s in (0:ℝ)..1, gap μ.rule ν a b s) +
    (∫ s in Set.Ioi (1:ℝ), gap μ.rule ν a b s) ≤
      π * (3 * exp (-(q:ℝ) * log (5/4) / 8)) := by
  let r := order q x
  let M := mass x r
  let E := exp (-(energy x)/4)
  have ep : 0 < E := exp_pos _
  obtain ⟨hrq, hr, hb, hd, hl⟩ := low (by omega : 16 ≤ q) hm a b hx he

  have hr8 : (8:ℝ) ≤ r := by exact_mod_cast (show 8 ≤ r by unfold r; omega)
  have hmB : M ≤ B q := by unfold B A; rwa [he] at hb
  have hm1 := hmB.trans_lt (bounds hq).1
  have hmE : M ≤ 0.006 * E := by
    unfold E
    rw [he, neg_div, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_right hmB (exp_pos _).le).trans (bounds hq).2.le
  have hL : (∫ s in (0:ℝ)..1, gap μ.rule ν a b s) ≤ 0.006/256 * E := by
    refine hl.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hmE (by norm_num) (by nlinarith)
  let H := fun ρ : Rule κ n => ρ.sum (fun t => fraction (a*t+b)) / 2
  have hI : 41/100 ≤ H μ.rule := by
    simpa [H, Rule.sum, Input.rule, funext hx] using input16 x hq he
  have ht : |H μ.rule - H ν| ≤ M := by
    have e := (Complex.abs_re_le_norm _).trans
      (show ‖Moment.slope μ.rule a b 1 - Moment.slope ν a b 1‖ ≤ M by
        simpa using hd 1 ⟨zero_lt_one, le_rfl⟩)
    rw [Complex.sub_re, real_slope, real_slope, neg_div, neg_div, neg_sub_neg, abs_sub_comm] at e
    exact e

  have hu : 2/5 < H μ.rule := by linarith
  have hv : 2/5 < H ν := by linarith [(abs_le.mp ht).2]
  have hE : exp (logPhi μ.rule a b 1).re = E := by
    simp [real_log, Rule.sum, Input.rule, E, energy, funext hx]
  let D := exp (0.0033/16)
  have hF : exp (logPhi ν a b 1).re ≤ D * E := by
    have h := (Complex.abs_re_le_norm _).trans (endpoint16 μ ν a b M hr hd)
    rw [Complex.sub_re] at h
    have ht' : M / (2*r) ≤ 0.0033/16 :=
      div_le_div₀ (by norm_num) hm1.le (by norm_num) (by linarith)
    unfold D
    rw [← hE, ← exp_add, exp_le_exp]
    linarith [(abs_le.mp h).1]
  have bound : ∀ s : ℝ, 1 < s → 0 ≤ gap μ.rule ν a b s ∧
      gap μ.rule ν a b s ≤ (1+D) * E * s ^ (-7/5:ℝ) := by
    intro s hs
    have hp : 0 < s := zero_lt_one.trans hs
    refine ⟨div_nonneg (norm_nonneg _) hp.le, ?_⟩
    have aux (ρ : Rule κ n) (h : 2/5 ≤ H ρ) :
        ‖Complex.exp (logPhi ρ a b s)‖ / s ≤ exp (logPhi ρ a b 1).re * s^(-7/5:ℝ) := by
      simp only [Complex.norm_exp, real_log, one_mul]
      exact decay ρ (fun t => a*t+b) hs.le h
    unfold gap
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) hp.le).trans ?_
    rw [add_div]
    refine (add_le_add (aux μ.rule hu.le) (aux ν hv.le)).trans ?_
    rw [← add_mul, hE]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  constructor
  · have hc (ρ : Rule κ n) : Continuous (logPhi ρ a b) :=
      continuous_iff_continuousAt.mpr fun s => (hasSlope ρ a b s).continuousAt
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-7/5:ℝ) < -1) zero_lt_one).const_mul
      ((1+D)*E)).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    · unfold gap
      apply Measurable.aestronglyMeasurable
      have := hc μ.rule
      have := hc ν
      fun_prop
    rw [norm_eq_abs, abs_of_nonneg (bound s hs).1]
    exact (bound s hs).2
  have hg := tail_bound bound

  rw [show -(q:ℝ) * log (5/4) / 8 = -(energy x)/4 by rw [he]; ring]
  change _ ≤ π * (3 * E)
  refine (add_le_add hL hg).trans ?_
  have hc := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pi_pos).mp coefficient).le ep.le
  unfold C at hc
  unfold D
  linarith only [hc]

theorem projection16 (hq : 16 ≤ q) (hm : Matches μ ν (2*q-2)) :
    dProj μ.rule ν ≤ min 1 (3 * exp (-(q : ℝ) * log (5/4) / 8)) :=
  projectionBound_of_combined μ ν hq hm (combined16 μ ν hq hm)

theorem rectangle16 (hq : 16 ≤ q) (hm : Matches μ ν (2*q-2)) :
    dRect μ.rule ν ≤ min 1 (3 * exp (-(q : ℝ) * log (5/4) / 8)) :=
  (dRect_le_dProj μ.rule ν μ.positive).trans (projection16 μ ν hq hm)

end Spectral.Q16
