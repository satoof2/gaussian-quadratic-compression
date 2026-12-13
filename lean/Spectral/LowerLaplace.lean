module

public import Spectral.Distances
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public noncomputable section
open MeasureTheory
namespace Spectral
variable {κ : ℝ} {n : ℕ}

def lowerLaplace (ρ : Rule κ n) (s : ℂ) : ℂ :=
  ∫ u, Complex.exp (-s * (ρ.Q u : ℂ) / 2) ∂ρ.law

def lowerLog (ρ : Rule κ n) (s : ℂ) : ℂ :=
  ∑ i, (-(ρ.mass i : ℂ) / 2) * Complex.log (1 + s * (ρ.node i : ℂ))

open ProbabilityTheory Filter Topology Set Complex

private theorem gamma_complex {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re < 1/2) :
    complexMGF id (gammaMeasure a (1/2)) z =
      exp (-(a : ℂ) * log (1-2*z)) := by
  let S := {w : ℂ | w.re < 1/2}
  have hS : IsPreconnected S :=
    ((convex_Iio ((1:ℝ)/2)).linear_preimage Complex.reLm).isPreconnected
  have h₁ : AnalyticOnNhd ℂ (complexMGF id (gammaMeasure a (1/2))) S := by
    apply analyticOnNhd_complexMGF.mono
    intro w hw
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (gt_mem_nhds (show w.re < 1/2 from hw)) fun t ht => ?_
    by_contra h
    have e : mgf id (gammaMeasure a (1/2)) t = 0 := integral_undef h
    rw [gamma_mgf ha ht] at e
    exact (Real.rpow_pos_of_pos (inv_pos.mpr (by change t < 1/2 at ht; linarith)) _).ne' e
  have h₂ : AnalyticOnNhd ℂ (fun w => exp (-(a : ℂ) * log (1-2*w))) S := by
    intro w hw
    have h : AnalyticAt ℂ (fun x : ℂ => 1-2*x) w := by fun_prop
    apply AnalyticAt.cexp
    refine analyticAt_const.mul (h.clog ?_)
    apply Or.inl
    change w.re < 1/2 at hw
    simp
    linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq h₁ h₂ hS
    (z₀ := 0) (by simp [S]) ?_ hz
  have hr : ∃ᶠ t : ℝ in 𝓝[≠] 0, complexMGF id (gammaMeasure a (1/2)) t =
      exp (-(a : ℂ) * log (1-2*(t : ℂ))) := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht
    change t < 1/2 at ht
    have hp : 0 < 1-2*t := by linarith
    rw [complexMGF_ofReal, gamma_mgf ha ht, Real.rpow_def_of_pos (inv_pos.mpr hp),
      Real.log_inv, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_log hp.le]
    push_cast
    congr 1
    ring
  rw [frequently_iff_seq_forall] at hr ⊢
  obtain ⟨xs, hx, hxs⟩ := hr
  refine ⟨fun i => (xs i : ℂ), ?_, hxs⟩
  rw [tendsto_nhdsWithin_iff] at hx ⊢
  exact ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hx.1,
    by simpa using hx.2⟩

private lemma re_half {s : ℂ} (hs : ‖s - 1‖ ≤ 1/2) : 1/2 ≤ s.re := by
  have h := (abs_le.mp ((abs_re_le_norm _).trans hs)).1
  simp only [sub_re, one_re] at h
  linarith

theorem lowerLaplace_eq (ρ : Rule κ n) (s : ℂ) (hs : ‖s - 1‖ ≤ 1/2) :
    lowerLaplace ρ s = Complex.exp (lowerLog ρ s) := by
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (ρ.mass i / 2) (1/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (half_pos (ρ.positive i)) (by norm_num)
  let z := fun i => -s * (ρ.node i : ℂ) / 2
  have he (u : Fin ρ.size → ℝ) : -s * (ρ.Q u : ℂ) / 2 = ∑ i, z i * u i := by
    simp only [Rule.Q, ofReal_sum, ofReal_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by unfold z; ring
  unfold lowerLaplace lowerLog Rule.law
  simp_rw [he, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => exp (z i * x))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hz : (z i).re < 1/2 := by
    simp [z, div_ofNat_re]
    nlinarith [(ρ.bounds i).1, re_half hs]
  change complexMGF id (gammaMeasure (ρ.mass i / 2) (1/2)) (z i) = _
  rw [gamma_complex (half_pos (ρ.positive i)) hz]
  push_cast
  rw [show 1 - 2 * z i = 1 + s * (ρ.node i : ℂ) by unfold z; ring, neg_div]

private theorem Q_nonneg (ρ : Rule κ n) : ∀ᵐ u ∂ρ.law, 0 ≤ ρ.Q u := by
  have hp (a : ℝ) : ∀ᵐ x ∂gammaMeasure a (1/2), 0 < x := by
    rw [ae_iff]
    simp only [not_lt]
    change gammaMeasure a (1/2) (Iic 0) = 0
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
      ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (ρ.mass i / 2) (1/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (half_pos (ρ.positive i)) (by norm_num)
  have hu : ∀ᵐ u ∂ρ.law, ∀ i, 0 < u i :=
    ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually (hp (ρ.mass i / 2))
  filter_upwards [hu] with u h
  exact Finset.sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (ρ.bounds i).1) (h i).le

private def kernel (ρ : Rule κ n) (a : ℂ) (t : ℝ) :=
  (ρ.cdf (fun _ q => q) t : ℂ) * exp (a*t)

private theorem laplace_cdf (ρ : Rule κ n) (a : ℂ) (ha : a.re < 0) :
    IntegrableOn (kernel ρ a) (Ioi 0) ∧
    (∫ u, exp (a * (ρ.Q u : ℂ)) ∂ρ.law) = -a * ∫ t in Ioi 0, kernel ρ a t := by
  let F := fun (t : ℝ) (u : Fin ρ.size → ℝ) =>
    {v | ρ.Q v ≤ t}.indicator (fun _ => exp (a*t)) u
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod ρ.law) := by
    have hi := (integrableOn_exp_mul_complex_Ioi ha 0).integrable.comp_fst ρ.law
    have hm : MeasurableSet {p : ℝ × (Fin ρ.size → ℝ) | ρ.Q p.2 ≤ p.1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact hi.indicator hm
  have hF (t : ℝ) : (∫ u, F t u ∂ρ.law) = kernel ρ a t := by
    unfold F kernel Rule.cdf
    rw [integral_indicator_const _ (measurableSet_le ρ.measurable_Q measurable_const),
      Complex.real_smul]
  simp_rw [← funext hF]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [integral_integral_swap hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Q_nonneg ρ] with u hu
  have he : (fun t => F t u) = (Ici (ρ.Q u)).indicator (fun t => exp (a*t)) := by
    ext t
    simp [F, Set.indicator]
  have hzero : Ioi (0:ℝ) =ᵐ[volume] Ici 0 := Ioi_ae_eq_Ici
  rw [he, Measure.restrict_congr_set hzero, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ici.mpr hu),
    integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi ha]
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  field_simp

theorem lowerLaplace_gap (ρ ν : Rule κ n) (s : ℂ) (hs : ‖s - 1‖ ≤ 1/2) :
    ‖lowerLaplace ρ s - lowerLaplace ν s‖ ≤ 3 * dK ρ ν (fun _ q => q) := by
  let a := -s / 2
  have ha : a.re < 0 := by simp [a, div_ofNat_re]; linarith [re_half hs]
  have he (μ : Rule κ n) : lowerLaplace μ s = -a * ∫ t in Ioi 0, kernel μ a t := by
    rw [← (laplace_cdf μ a ha).2]
    unfold lowerLaplace
    congr 1
    funext u
    simp only [a, div_mul_eq_mul_div]
  let d := dK ρ ν (fun _ q => q)
  have hd : 0 ≤ d := (abs_nonneg _).trans (cdf_gap_le_dK ρ ν _ 0)
  rw [he, he, ← mul_sub, norm_mul, norm_neg,
      ← integral_sub (laplace_cdf ρ a ha).1 (laplace_cdf ν a ha).1]
  calc
    _ ≤ ‖a‖ * ∫ t in Ioi 0, d * Real.exp (a.re * t) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi ha 0).integrable.const_mul d)
      filter_upwards with t
      unfold kernel
      rw [← sub_mul, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, norm_exp,
        mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (cdf_gap_le_dK ρ ν _ t) (Real.exp_pos _).le
    _ ≤ 3 * d := by
      rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero]
      have hn : ‖s‖ ≤ 3/2 := by
        have h := norm_add_le (s - 1) 1
        rw [sub_add_cancel, norm_one] at h
        linarith
      have H : ‖a‖ ≤ 3 * (-a.re) := by
        simp [a, div_ofNat_re]
        linarith [re_half hs]
      calc
        _ = (‖a‖ / (-a.re)) * d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (neg_pos.mpr ha)).mpr H) hd

#print axioms lowerLaplace_eq
#print axioms lowerLaplace_gap
end Spectral
