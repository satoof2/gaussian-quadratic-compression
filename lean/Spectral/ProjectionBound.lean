module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Spectral.Distances
public import Spectral.MomentBound

@[expose] public noncomputable section
open MeasureTheory Real
namespace Spectral
variable {κ : ℝ} {n q : ℕ} (μ : Input κ n) (ν : Rule κ n)

namespace Projection

theorem small (hq : q ≤ 32) : 1 ≤ 3 * exp (-(q : ℝ) * log (5/4) / 8) := by
  rw [neg_mul, neg_div, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul,
    ← le_log_iff_exp_le (by norm_num : (0:ℝ) < 3)]
  have h : (q:ℝ) ≤ 32 := by exact_mod_cast hq
  have e := log_le_log (by norm_num : (0:ℝ) < (5/4)^4) (by norm_num : (5/4:ℝ)^4 ≤ 3)
  rw [log_pow] at e
  push_cast at e
  nlinarith [log_pos (by norm_num : (1:ℝ) < 5/4)]

private theorem geometric (hq : 32 ≤ q) :
    5/2 * (q:ℝ) * (5/8:ℝ)^q ≤ 1/100 := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (32:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (5/8:ℝ)^k by positivity),
      show 0 ≤ (5/8:ℝ)^k by positivity]

theorem residual (hq : 32 ≤ q) :
    20 * ((q:ℝ) * log (5/4) / 2) * (5/16:ℝ)^((q:ℝ)/2) ≤
      1/100 * exp (-((q:ℝ) * log (5/4) / 2) / 4) := by
  rw [neg_div, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_assoc]
  have he : exp ((q * log (5/4) / 2) / 4) ≤ (5/4:ℝ)^((q:ℝ)/2) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q)
      (log_pos (by norm_num : (1:ℝ) < 5/4)).le]
  refine le_trans ?_ (geometric hq)
  have h : (5/8:ℝ)^q = (5/16:ℝ)^((q:ℝ)/2) * (5/4:ℝ)^((q:ℝ)/2) := by
    rw [← mul_rpow (by norm_num) (by norm_num), show (5/16:ℝ)*(5/4) = (5/8)^2 by norm_num,
      ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 5/8)]
    push_cast
    rw [show (2:ℝ)*(q/2:ℝ) = q by ring, rpow_natCast]
  rw [h]
  gcongr ?_ * (_ * ?_)
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4))
    (Nat.cast_nonneg (α := ℝ) q)]

open Finset

def fraction (x : ℝ) := x^2 / (1+x^2)

theorem slope_input (x : Fin n → ℝ) (hq : 32 ≤ q)
    (hx : (∑ i, log (1+x i^2)) = q * log (5/4) / 2) :
    9/20 ≤ (∑ i, fraction (x i)) / 2 := by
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
  have he : 10 ≤ exp (q * log (5/4) / 2) := by
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 10)]
    have ht := log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ (5/4)^16)
    rw [log_pow] at ht
    push_cast at ht
    have : (32:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [log_pos (by norm_num : (1:ℝ) < 5/4)]
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10) he,
    one_div (exp (q * log (5/4) / 2))]

theorem log_growth (x : ℝ) {s : ℝ} (hs : 0 < s) :
    log (1+x^2) + 2 * fraction x * log s ≤ log (1+(s*x)^2) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    (show s^2 ∈ Set.Ioi (0:ℝ) from sq_pos_of_pos hs)
    (show 0 ≤ 1/(1+x^2) by positivity)
    (show 0 ≤ fraction x by unfold fraction; positivity)
    (by unfold fraction; field_simp)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one, log_pow, Nat.cast_ofNat] at h
  rw [show 1/(1+x^2) + fraction x * s^2 = (1+(s*x)^2)/(1+x^2) by
    unfold fraction; field_simp, log_div (by positivity) (by positivity)] at h
  linarith


theorem slope_transfer {a b M : ℝ} (ha : 9/20 ≤ a) (hm : M ≤ 1/100)
    (hd : |a-b| ≤ M) : 2/5 ≤ a ∧ 2/5 ≤ b := by
  constructor <;> linarith [(le_abs_self (a-b)).trans hd]

theorem decay (ρ : Rule κ n) (x : ℝ → ℝ) {s : ℝ} (hs : 1 ≤ s)
    (hh : 2/5 ≤ ρ.sum (fun t => fraction (x t)) / 2) :
    exp (-(ρ.sum fun t => log (1+(s*x t)^2))/4) / s ≤
      exp (-(ρ.sum fun t => log (1+x t^2))/4) * s ^ (-7/5:ℝ) := by
  have hp := zero_lt_one.trans_le hs
  have h : ρ.sum (fun t => log (1+x t^2)) +
      2 * ρ.sum (fun t => fraction (x t)) * log s ≤
      ρ.sum (fun t => log (1+(s*x t)^2)) := by
    unfold Rule.sum
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (log_growth (x (ρ.node i)) hp) (ρ.positive i).le]
  rw [rpow_def_of_pos hp, ← exp_add, div_le_iff₀ hp]
  conv_rhs => rhs; rw [← exp_log hp]
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hh (log_nonneg hs)]

theorem tail_bound {f : ℝ → ℝ} {C : ℝ} (hf : ∀ s : ℝ, 1 < s →
    0 ≤ f s ∧ f s ≤ C * s ^ (-7/5:ℝ)) :
    (∫ s in Set.Ioi (1:ℝ), f s) ≤ C * (5/2) := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-7/5:ℝ) < -1) zero_lt_one
  refine (integral_mono_of_nonneg
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (hf s hs).1)
    (hi.const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (hf s hs).2)).trans ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, one_rpow]
  exact le_of_eq (by ring)

open Filter Topology ProbabilityTheory

theorem gamma_transform {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re < 1/2) :
    complexMGF id (gammaMeasure a (1/2)) z =
      Complex.exp (- (a:ℂ) * Complex.log (1-2*z)) := by
  let P := gammaMeasure a (1/2)
  let : IsProbabilityMeasure P := isProbabilityMeasure_gammaMeasure ha (by norm_num)
  have hreal (x : ℝ) (hx : x < 1/2) : mgf id P x = exp (-a * log (1-2*x)) := by
    have hp : 0 < 1-2*x := by linarith
    have e := gamma_scale ha hp (fun _ => 1)
    rw [show (1-(1-2*x))/2 = x by ring] at e
    change (∫ t, exp (x*t) * 1 ∂P) = _ * ∫ _t, (1:ℝ) ∂P at e
    rw [inv_rpow hp.le, rpow_def_of_pos hp, mul_comm (log _)] at e
    simpa [mgf, neg_mul, exp_neg] using e
  have hi : Set.Iio (1/2:ℝ) ⊆ integrableExpSet id P := by
    intro x hx
    by_contra hn
    exact (exp_pos _).ne' ((hreal x hx).symm.trans (integral_undef hn))
  let U := {w : ℂ | w.re < 1/2}
  have h1 : AnalyticOnNhd ℂ (complexMGF id P) U := fun _ hw =>
    analyticAt_complexMGF (interior_maximal hi isOpen_Iio hw)
  have h2 : AnalyticOnNhd ℂ (fun w => Complex.exp (-(a:ℂ) * Complex.log (1-2*w))) U := by
    intro w hw
    have he : (1-2*w) ∈ Complex.slitPlane := by
      left
      change w.re < 1/2 at hw
      simp
      linarith
    exact (analyticAt_const.mul ((analyticAt_const.sub
      (analyticAt_const.mul analyticAt_id)).clog he)).cexp
  have hc : Convex ℝ U := (convex_Iio (1/2:ℝ)).linear_preimage Complex.reLm
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq h1 h2 hc.isPreconnected
    (z₀ := ((0:ℝ):ℂ)) (by simp [U]) ?_ hz
  have hf : ∃ᶠ x : ℝ in 𝓝[≠] 0, x < 1/2 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds |>.frequently
  rw [frequently_iff_seq_forall] at hf ⊢
  obtain ⟨xs, ht, he⟩ := hf
  refine ⟨fun i => xs i, ?_, fun i => ?_⟩
  · rw [tendsto_nhdsWithin_iff] at ht ⊢
    exact ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp ht.1, by simpa using ht.2⟩
  · rw [complexMGF_ofReal, hreal _ (he i), Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_log (by linarith [he i])]
    push_cast
    rfl

open Moment

def linear (ρ : Rule κ n) (a b : ℝ) (u : Fin ρ.size → ℝ) :=
  (a * ρ.Q u + b * ρ.R u) / 2

theorem transform (ρ : Rule κ n) (a b s : ℝ) :
    (∫ u, Complex.exp (Complex.I * s * linear ρ a b u) ∂ρ.law) =
      Complex.exp (logPhi ρ a b s) := by
  let z := fun i => Complex.I * s * ↑(a * ρ.node i + b) / 2
  have h (u : Fin ρ.size → ℝ) :
      Complex.exp (Complex.I * s * linear ρ a b u) =
        ∏ i, Complex.exp (z i * u i) := by
    rw [← Complex.exp_sum]
    congr 1
    unfold linear Rule.Q Rule.R z
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (ρ.mass i / 2) (1/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (half_pos (ρ.positive i)) (by norm_num)
  simp_rw [h]
  rw [Rule.law, integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp (z i * x)),
    logPhi, avg, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hz : (z i).re < 1/2 := by simp [z]
  refine (gamma_transform (half_pos (ρ.positive i)) hz).trans ?_
  rw [show 1-2*z i = den s (a * ρ.node i + b) by unfold den z; ring]
  push_cast
  congr 1
  ring


theorem real_log (ρ : Rule κ n) (a b s : ℝ) :
    (logPhi ρ a b s).re = -(ρ.sum fun t => log (1+(s*(a*t+b))^2))/4 := by
  have e (x : ℝ) : log ‖den s x‖ = log (1+(s*x)^2)/2 := by
    rw [← show ‖den s x‖^2 = 1+(s*x)^2 by
      simp [den, Complex.sq_norm, Complex.normSq_apply]; ring, log_pow]
    push_cast
    ring
  simp [logPhi, avg, Complex.re_sum, Complex.log_re, e, Rule.sum, ← mul_div_assoc,
    ← Finset.sum_div]
  ring

theorem real_slope (ρ : Rule κ n) (a b : ℝ) :
    (slope ρ a b 1).re = -(ρ.sum fun t => fraction (a*t+b))/2 := by
  have e (x : ℝ) : ((-Complex.I * ↑x) / den 1 x).re = fraction x := by
    simp [Complex.div_re, den, Complex.normSq_apply, fraction]
    ring
  unfold Moment.slope avg
  rw [neg_div, neg_mul, Complex.neg_re]
  simp only [Complex.mul_re, Complex.re_sum, e, Rule.sum]
  simp
  ring

theorem endpoint (a b M : ℝ) {r : ℕ} (hr : 0 < r) (hM : 0 ≤ M)
    (hd : ∀ s ∈ Set.Ioc (0:ℝ) 1, s * ‖slope μ.rule a b s - slope ν a b s‖ ≤ M * s^(2*r)) :
    ‖logPhi μ.rule a b 1 - logPhi ν a b 1‖ ≤ M := by
  let F := fun s => logPhi μ.rule a b (1-s) - logPhi ν a b (1-s)
  have h : ‖F 1 - F 0‖ ≤ M := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun s => (slope μ.rule a b (1-s) - slope ν a b (1-s)) * (-1:ℝ))
      (fun s _ => ?_) ?_
    · simpa [Function.comp_def, F, smul_eq_mul, mul_comm] using
        (((hasSlope μ.rule a b (1-s)).sub (hasSlope ν a b (1-s))).scomp s
          ((hasDerivAt_id' s).const_sub (1:ℝ))).hasDerivWithinAt (s := Set.Icc 0 1)
    intro s hs
    simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, norm_neg]
    have ht := sub_pos.mpr hs.2
    have hu := sub_le_self (1:ℝ) hs.1
    apply le_of_mul_le_mul_left _ ht
    exact (hd _ ⟨ht, hu⟩).trans (by
      rw [mul_comm (1-s)]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le hu (by omega)) hM)
  rw [norm_sub_rev] at h
  simpa [F, show ∀ ρ : Rule κ n, logPhi ρ a b 0 = 0 from fun ρ => by
    simp [logPhi, avg, den]] using h


def gap (ρ σ : Rule κ n) (a b s : ℝ) :=
  ‖Complex.exp (logPhi ρ a b s) - Complex.exp (logPhi σ a b s)‖ / s

theorem combined (hq : 32 ≤ q) (hm : Matches μ ν (2*q-2)) (a b : ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, x i = a*μ.node i+b)
    (he : energy x = q * log (5/4) / 2) :
    IntegrableOn (gap μ.rule ν a b) (Set.Ioi 1) volume ∧
    (∫ s in (0:ℝ)..1, gap μ.rule ν a b s) +
    (∫ s in Set.Ioi (1:ℝ), gap μ.rule ν a b s) ≤
      8 * exp (-(q:ℝ) * log (5/4) / 8) := by
  let r := order q x
  let M := mass x r
  let E := exp (-(energy x)/4)
  have ep : 0 < E := exp_pos _
  have en : E ≤ 1 := exp_le_one_iff.mpr (by
    rw [he]; have := log_pos (by norm_num : (1:ℝ) < 5/4)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
  obtain ⟨_, hr, hb, hd, hl⟩ := low (by omega : 16 ≤ q) hm a b hx he
  have hM : 0 ≤ M := sum_nonneg fun i _ => sq_nonneg _
  have hmE : M ≤ 1/100 * E := hb.trans (by unfold E; rw [he]; exact residual hq)
  have hm1 : M ≤ 1/100 := by linarith
  have hL : (∫ s in (0:ℝ)..1, gap μ.rule ν a b s) ≤ 1/100 * E := by
    refine hl.trans ((div_le_self hM ?_).trans hmE)
    have h : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
    change 1 ≤ 4 * (r:ℝ)^2
    nlinarith
  let H := fun ρ : Rule κ n => ρ.sum (fun t => fraction (a*t+b)) / 2
  have hI : 9/20 ≤ H μ.rule := by
    simpa [H, Rule.sum, Input.rule, funext hx] using slope_input x hq he
  have ht : |H μ.rule - H ν| ≤ M := by
    have e := (Complex.abs_re_le_norm _).trans
      (show ‖Moment.slope μ.rule a b 1 - Moment.slope ν a b 1‖ ≤ M by
        simpa using hd 1 ⟨zero_lt_one, le_rfl⟩)
    rw [Complex.sub_re, real_slope, real_slope, neg_div, neg_div, neg_sub_neg, abs_sub_comm] at e
    exact e
  obtain ⟨hu, hv⟩ := slope_transfer hI hm1 ht
  have hE : exp (logPhi μ.rule a b 1).re = E := by
    simp [real_log, Rule.sum, Input.rule, E, energy, funext hx]
  have hF : exp (logPhi ν a b 1).re ≤ 2 * E := by
    have h := (Complex.abs_re_le_norm _).trans (endpoint μ ν a b M hr hM hd)
    rw [Complex.sub_re] at h
    have e := exp_bound_div_one_sub_of_interval hM (show M < 1 by linarith)
    have et : exp M ≤ 2 := e.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    refine le_trans (exp_le_exp.mpr (show (logPhi ν a b 1).re ≤ M + (logPhi μ.rule a b 1).re by
      linarith [(abs_le.mp h).1])) ?_
    rw [exp_add, hE]
    gcongr
  have bound : ∀ s : ℝ, 1 < s → 0 ≤ gap μ.rule ν a b s ∧
      gap μ.rule ν a b s ≤ 3 * E * s ^ (-7/5:ℝ) := by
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
    refine (add_le_add (aux μ.rule hu) (aux ν hv)).trans ?_
    rw [← add_mul, hE]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  constructor
  · have hc (ρ : Rule κ n) : Continuous (logPhi ρ a b) :=
      continuous_iff_continuousAt.mpr fun s => (hasSlope ρ a b s).continuousAt
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-7/5:ℝ) < -1) zero_lt_one).const_mul
      (3*E)).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    · unfold gap
      apply Measurable.aestronglyMeasurable
      have := hc μ.rule
      have := hc ν
      fun_prop
    rw [norm_eq_abs, abs_of_nonneg (bound s hs).1]
    exact (bound s hs).2
  have hg := tail_bound bound
  rw [show -(q:ℝ) * log (5/4) / 8 = -(energy x)/4 by rw [he]; ring]
  change _ ≤ 8 * E
  linarith

open Set


def kernel (d x s : ℝ) := exp (-d*s) * sin (s*x) / s

theorem kernel_bound (d x : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖kernel d x s‖ ≤ exp (-d*s) * |x| := by
  rw [kernel, norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hs,
    div_le_iff₀ hs, mul_assoc, mul_comm |x|]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simpa [abs_mul, abs_of_pos hs] using (abs_sin_le_abs : |sin (s*x)| ≤ |s*x|)

theorem kernel_integral {d : ℝ} (hd : 0 < d) (x : ℝ) :
    (∫ s in Ioi (0:ℝ), kernel d x s) = arctan (x/d) := by
  let F := fun y => (∫ s in Ioi (0:ℝ), kernel d y s) - arctan (y/d)
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0
  have hh (y : ℝ) : HasDerivAt F 0 y := by
    let G := fun y s : ℝ => exp (-d*s) * cos (s*y)
    have hg : (∫ s in Ioi (0:ℝ), G y s) = d/(d^2+y^2) := by
      let z := -(d:ℂ) + y * Complex.I
      have hz : z.re < 0 := by simp [z, hd]
      have e (s : ℝ) : G y s = (Complex.exp (z*s)).re := by
        simp [G, Complex.exp_re, z, mul_comm]
      simp_rw [e]
      simp only [← RCLike.re_to_complex]
      rw [integral_re (integrableOn_exp_mul_complex_Ioi hz _), integral_exp_mul_complex_Ioi hz]
      simp [Complex.div_re, z, Complex.normSq_apply]
      ring
    have hk : IntegrableOn (kernel d y) (Ioi 0) volume :=
      (hi.mul_const |y|).mono' (by unfold kernel; apply Measurable.aestronglyMeasurable; fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => kernel_bound d y hs)
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := kernel d) (F' := G) (x₀ := y) univ_mem
      (.of_forall fun _ => by unfold kernel; apply Measurable.aestronglyMeasurable; fun_prop) hk (by unfold G; fun_prop)
      (ae_of_all _ fun s u _ => by
        rw [norm_eq_abs]
        unfold G
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _))
      hi (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs u _ => by
        have hp : 0 < s := hs
        convert (((hasDerivAt_id' u).const_mul s).sin.const_mul (exp (-d*s))).div_const s using 1
        · rfl
        unfold G
        field_simp)).2
    rw [hg] at h
    convert h.sub ((hasDerivAt_id' y).div_const d).arctan using 1
    have : 0 < d^2+y^2 := by positivity
    field_simp
    ring
  have e := is_const_of_deriv_eq_zero (fun y => (hh y).differentiableAt)
    (fun y => (hh y).deriv) x 0
  simpa [F, kernel, sub_eq_zero] using e

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

def smooth (P : Measure Ω) (X : Ω → ℝ) (t d s : ℝ) :=
  ∫ u, kernel d (X u - t) s ∂P

theorem smooth_eq (hX : Measurable X) (hi : Integrable X P) (t : ℝ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (smooth P X t d) (Ioi 0) volume ∧
    (∫ s in Ioi (0:ℝ), smooth P X t d s) = ∫ u, arctan ((X u - t)/d) ∂P := by
  have h : Integrable (Function.uncurry fun s u => kernel d (X u - t) s)
      ((volume.restrict (Ioi 0)).prod P) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).mul_prod
      (hi.sub (integrable_const t)).abs).mono' ?_ ?_
    · simp only [kernel]
      apply Measurable.aestronglyMeasurable
      fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioi)] with p hp
    exact kernel_bound d _ hp
  refine ⟨h.integral_prod_left, ?_⟩
  unfold smooth
  rw [integral_integral_swap h]
  simp_rw [kernel_integral hd]

theorem smooth_char (hX : Measurable X) (P : Measure Ω) [IsProbabilityMeasure P] (t d s : ℝ) :
    smooth P X t d s = exp (-d*s) * (Complex.exp (Complex.I * s * (-t:ℝ)) *
      ∫ u, Complex.exp (Complex.I * s * X u) ∂P).im / s := by
  let f := fun u => Complex.exp (Complex.I * s * (-t:ℝ)) *
      Complex.exp (Complex.I * s * X u)
  have hi : Integrable f P := by
    refine (integrable_const (1:ℝ)).mono' (by unfold f; fun_prop) (ae_of_all _ fun u => ?_)
    simp [f, Complex.norm_exp]
  have he (u : Ω) : sin (s*(X u-t)) = RCLike.im (f u) := by
    rw [RCLike.im_to_complex]
    simp [f, ← Complex.exp_add, Complex.exp_im, mul_add, sub_eq_add_neg, add_comm]
  unfold smooth kernel
  simp_rw [he]
  rw [integral_div, integral_const_mul, integral_im hi, RCLike.im_to_complex]
  unfold f
  rw [integral_const_mul]

def scale (k : ℕ) : ℝ := k+1

theorem smooth_limit (hX : Measurable X) (hi : Integrable X P) (t : ℝ) :
    Tendsto (fun k => ∫ s in Ioi (0:ℝ), smooth P X (t+(scale k)⁻¹) ((scale k)^2)⁻¹ s)
      atTop (𝓝 (π/2 - P.real {u | X u ≤ t} * π)) := by
  let A := {u | X u ≤ t}
  have ha : MeasurableSet A := measurableSet_le hX measurable_const
  have hp (k : ℕ) : 0 < scale k := by unfold scale; positivity
  have he (k : ℕ) := (smooth_eq hX hi (t+(scale k)⁻¹)
    (inv_pos.mpr (sq_pos_of_pos (hp k)))).2
  simp_rw [he]
  have hlim : Tendsto scale atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have e : π/2 - P.real A * π = ∫ u, π/2 - A.indicator (fun _ => π) u ∂P := by
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator ha),
      integral_indicator ha, setIntegral_const]
    simp [smul_eq_mul]
  rw [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => π/2)
    (fun k => by fun_prop) (integrable_const _) (fun k => ae_of_all _ fun u => ?_)
    (ae_of_all _ fun u => ?_)
  · rw [norm_eq_abs]
    exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
  have eq (k : ℕ) : (X u - (t+(scale k)⁻¹))/((scale k)^2)⁻¹ =
      ((X u-t)*scale k - 1) * scale k := by
    have := hp k
    field_simp
    ring
  simp_rw [eq]
  by_cases hu : X u ≤ t
  · rw [indicator_of_mem (show u ∈ A from hu), show π/2 - π = -(π/2) by ring]
    apply tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds |>.comp
    refine tendsto_atBot_mono (fun k => ?_) (tendsto_neg_atTop_atBot.comp hlim)
    change _ ≤ -(scale k)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sq_nonneg (scale k))]
  rw [indicator_of_notMem (show u ∉ A from hu), sub_zero]
  apply tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
  simp_rw [sub_eq_add_neg _ (1:ℝ)]
  exact (tendsto_atTop_add_const_right _ (-1) (hlim.const_mul_atTop (sub_pos.mpr (not_le.mp hu)))).atTop_mul_atTop₀ hlim

theorem inversion {Ω' : Type} [MeasurableSpace Ω'] {S : Measure Ω'} [IsProbabilityMeasure S]
    {Y : Ω' → ℝ} (hX : Measurable X) (hi : Integrable X P) (hY : Measurable Y)
    (hj : Integrable Y S) (t : ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0) volume)
    (he : ∀ s : ℝ, 0 < s → g s = ‖(∫ u, Complex.exp (Complex.I * s * X u) ∂P) -
      (∫ u, Complex.exp (Complex.I * s * Y u) ∂S)‖ / s) :
    |P.real {u | X u ≤ t} - S.real {u | Y u ≤ t}| * π ≤ ∫ s in Ioi 0, g s := by
  have h := ((smooth_limit hX hi t).sub (smooth_limit hY hj t)).abs
  rw [show π/2 - P.real {u | X u ≤ t} * π - (π/2 - S.real {u | Y u ≤ t} * π) =
    -(P.real {u | X u ≤ t} - S.real {u | Y u ≤ t}) * π by ring, abs_mul, abs_neg,
    abs_of_pos pi_pos] at h
  refine le_of_tendsto h (Eventually.of_forall fun k => ?_)
  let w := t + (scale k)⁻¹
  let d := ((scale k)^2)⁻¹
  have hd : 0 < d := by unfold d scale; positivity
  change |(∫ s in Ioi (0:ℝ), smooth P X w d s) - ∫ s in Ioi (0:ℝ), smooth S Y w d s| ≤ _
  rw [← integral_sub (smooth_eq hX hi w hd).1 (smooth_eq hY hj w hd).1, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le hg
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  have hp : 0 < s := hs
  rw [he s hp, smooth_char hX, smooth_char hY, ← sub_div, ← mul_sub,
    ← Complex.sub_im, ← mul_sub, norm_eq_abs, abs_div, abs_of_pos hp, abs_mul,
    abs_of_pos (exp_pos _)]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hp.le))).trans ?_
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul]
  simp [Complex.norm_exp]


theorem integrable_linear (ρ : Rule κ n) (a b : ℝ) :
    Integrable (linear ρ a b) ρ.law := by
  let m := fun i => gammaMeasure (ρ.mass i / 2) (1/2)
  let _ : ∀ i, IsProbabilityMeasure (m i) :=
    fun i => isProbabilityMeasure_gammaMeasure (half_pos (ρ.positive i)) (by norm_num)
  have hu (i : Fin ρ.size) : Integrable (fun u => u i) ρ.law := by
    have h : Iio (1/2:ℝ) ⊆ integrableExpSet id (m i) := by
      intro t ht
      have hp : 0 < 1-2*t := by have : t < 1/2 := ht; linarith
      by_contra hn
      have hz : mgf id (m i) t = 0 := integral_undef hn
      unfold m at hz
      rw [gamma_mgf (half_pos (ρ.positive i)) ht] at hz
      exact (show 0 < (1-2*t)⁻¹ ^ (ρ.mass i/2) by positivity).ne' hz
    exact (measurePreserving_eval (μ := m) i).integrable_comp_of_integrable
      (integrable_of_mem_interior_integrableExpSet
        (interior_maximal h isOpen_Iio (show (0:ℝ) ∈ Iio (1/2:ℝ) by norm_num)))
  exact (((integrable_finsetSum _ (fun i _ => (hu i).const_mul (ρ.node i))).const_mul a).add
    ((integrable_finsetSum _ (fun i _ => hu i)).const_mul b)).div_const 2

theorem gap_low (ρ σ : Rule κ n) (a b : ℝ) :
    IntegrableOn (gap ρ σ a b) (Ioc 0 1) volume := by
  let F := fun s => Complex.exp (logPhi ρ a b s) - Complex.exp (logPhi σ a b s)
  have hf : Differentiable ℝ F := fun s =>
    (hasSlope ρ a b s).differentiableAt.cexp.sub (hasSlope σ a b s).differentiableAt.cexp
  have hc : Continuous (dslope F 0) := continuous_iff_continuousAt.mpr fun s => by
    by_cases h : s = 0
    · subst s; exact continuousAt_dslope_same.mpr (hf _)
    exact (continuousAt_dslope_of_ne h).mpr (hf s).continuousAt
  have hz : F 0 = 0 := by simp [F, logPhi, avg, den]
  refine (hc.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
  intro s hs
  change ‖dslope F 0 s‖ = _
  rw [dslope_of_ne _ hs.1.ne', _root_.slope, hz, vsub_eq_sub, sub_zero, sub_zero, norm_smul,
    norm_inv, norm_eq_abs, abs_of_pos hs.1, inv_mul_eq_div]
  rfl


theorem zero_direction (hq : 2 ≤ q) (hm : Matches μ ν (2*q-2)) (a b : ℝ)
    (h : ∀ i, a*μ.node i+b = 0) : ∀ i, a*ν.node i+b = 0 := by
  have e := affine_poly hm a b (Polynomial.X ^ 2) (by simp; omega)
  have hz : ∑ i, ν.mass i * (a*ν.node i+b)^2 = 0 := by
    apply Complex.ofReal_injective
    simp only [avg, Polynomial.eval_pow, Polynomial.eval_X, Input.rule, h, Complex.ofReal_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero] at e
    push_cast
    push_cast at e
    exact e.symm
  intro i
  have v := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (ν.positive j).le
    (sq_nonneg (a*ν.node j+b)))).mp hz i (mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left (ν.positive i).ne')

theorem projectionBound_of_combined (hq : 16 ≤ q) (hm : Matches μ ν (2*q-2))
    (hc : ∀ a b : ℝ, ∀ {x : Fin n → ℝ}, (∀ i, x i = a*μ.node i+b) →
      energy x = q * log (5/4) / 2 →
      IntegrableOn (gap μ.rule ν a b) (Ioi 1) volume ∧
      (∫ s in (0:ℝ)..1, gap μ.rule ν a b s) + (∫ s in Ioi (1:ℝ), gap μ.rule ν a b s) ≤
        π * (3 * exp (-(q:ℝ) * log (5/4) / 8))) :
    dProj μ.rule ν ≤ min 1 (3 * exp (-(q:ℝ) * log (5/4) / 8)) := by
  refine le_min (ciSup_le fun a => ciSup_le fun b => dK_le_one μ.rule ν _)
    (ciSup_le fun b => ciSup_le fun a => ciSup_le fun t => ?_)
  by_cases hu : ∃ i, a * μ.node i + b ≠ 0
  · have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    obtain ⟨T, ⟨ht, he⟩, _⟩ := Moment.split hu
      (div_pos (mul_pos hp (log_pos (by norm_num : (1:ℝ) < 5/4))) (by norm_num : (0:ℝ) < 2))
    obtain ⟨hi, hb⟩ := hc (T*a) (T*b) (fun i => by ring) he
    have hl := gap_low μ.rule ν (T*a) (T*b)
    have hg := hl.union hi
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hg
    have me (ρ : Rule κ n) : Measurable (linear ρ (T*a) (T*b)) := by unfold linear; fun_prop
    have h := inversion (me μ.rule) (integrable_linear μ.rule _ _) (me ν)
      (integrable_linear ν _ _) (T*t/2) hg (fun s _ => by rw [transform, transform]; rfl)
    have eq (ρ : Rule κ n) :
        ρ.law.real {u | linear ρ (T*a) (T*b) u ≤ T*t/2} =
          ρ.cdf (fun r y => b*r+a*y) t := by
      unfold Rule.cdf
      congr 1
      ext u
      simp only [mem_ofPred_eq, linear, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)]
      rw [show T*a*ρ.Q u+T*b*ρ.R u = T*(b*ρ.R u+a*ρ.Q u) by ring,
        mul_le_mul_iff_right₀ ht]
    rw [eq, eq, ← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hl hi, ← intervalIntegral.integral_of_le zero_le_one] at h
    exact le_of_mul_le_mul_right ((h.trans hb).trans_eq (mul_comm _ _)) pi_pos
  push Not at hu
  have hv := zero_direction μ ν (by omega) hm a b hu
  have eq (ρ : Rule κ n) (hz : ∀ i, a*ρ.node i+b = 0) :
      ρ.cdf (fun r y => b*r+a*y) t = if 0 ≤ t then 1 else 0 := by
    have e (u : Fin ρ.size → ℝ) : b*ρ.R u+a*ρ.Q u = 0 := by
      unfold Rule.R Rule.Q
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_eq_zero fun i _ => by linarith [congrArg (· * u i) (hz i)]
    by_cases ht : 0 ≤ t <;> simp [Rule.cdf, e, ht]
  rw [eq μ.rule hu, eq ν hv, sub_self, abs_zero]
  positivity

end Projection

theorem projectionBound (_hq : 2 ≤ q) (hm : Matches μ ν (2*q-2)) :
    dProj μ.rule ν ≤ min 1 (3 * exp (-(q : ℝ) * log (5/4) / 8)) := by
  refine le_min (ciSup_le fun a => ciSup_le fun b => dK_le_one μ.rule ν _) ?_
  by_cases h : q ≤ 32
  · exact (ciSup_le fun a => ciSup_le fun b => dK_le_one μ.rule ν _).trans (Projection.small h)
  apply (Projection.projectionBound_of_combined μ ν (by omega) hm ?_).trans (min_le_right _ _)
  intro a b x hx he
  obtain ⟨hi, hb⟩ := Projection.combined μ ν (by omega) hm a b hx he
  refine ⟨hi, hb.trans ?_⟩
  have hπ : 3 ≤ π := by
    have e := (abs_sin_le_abs : |sin (π/6)| ≤ |π/6|)
    rw [sin_pi_div_six, abs_of_pos (by positivity), abs_of_pos (by positivity)] at e
    linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

theorem rectangleBound_of_radial (hq : 2 ≤ q) (hm : Matches μ ν (2*q-2))
    {P : Measure ℝ} [IsProbabilityMeasure P]
    (hμ : RadialFormula μ.rule P) (hν : RadialFormula ν P) :
    dRect μ.rule ν ≤ min 1 (3 * exp (-(q : ℝ) * log (5/4) / 8)) :=
  (dRect_le_dProj_of_radial μ.rule ν μ.positive hμ hν).trans (projectionBound μ ν hq hm)
theorem rectangleBound (hq : 2 ≤ q) (hm : Matches μ ν (2*q-2)) :
    dRect μ.rule ν ≤ min 1 (3 * exp (-(q : ℝ) * log (5/4) / 8)) :=
  (dRect_le_dProj μ.rule ν μ.positive).trans (projectionBound μ ν hq hm)
end Spectral
