module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Spectral.Model
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace Spectral
variable {κ : ℝ} {n : ℕ} (ρ ν : Rule κ n)

instance Rule.law_probability : IsProbabilityMeasure ρ.law := by
  unfold Rule.law
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (ρ.mass i / 2) (1 / 2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (half_pos (ρ.positive i)) (by norm_num)
  infer_instance

abbrev dQ := dK ρ ν (fun _ q => q)
abbrev dRatio := dK ρ ν (fun r q => q / r)

private theorem gap_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (S : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure S]
    (A : Set α) (B : Set β) : |P.real A - S.real B| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
     (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

theorem dK_le_one (f : ℝ → ℝ → ℝ) : dK ρ ν f ≤ 1 :=
  ciSup_le fun _ => gap_le ρ.law ν.law _ _

theorem dK_le_dProj (a b : ℝ) :
    dK ρ ν (fun r q => a * r + b * q) ≤ dProj ρ ν := by
  unfold dProj
  refine le_ciSup_of_le ?_ a (le_ciSup_of_le ?_ b le_rfl)
  · exact ⟨1, Set.forall_mem_range.mpr fun _ => ciSup_le fun _ => dK_le_one ρ ν _⟩
  · exact ⟨1, Set.forall_mem_range.mpr fun _ => dK_le_one ρ ν _⟩

theorem dQ_le_dProj : dQ ρ ν ≤ dProj ρ ν := by
  simpa [dQ] using dK_le_dProj ρ ν 0 1

theorem rectCDF_tendsto (y : ℝ) :
    Tendsto (fun x => ρ.rectCDF x y) atTop (𝓝 (ρ.cdf (fun _ q => q) y)) := by
  let A := fun x : ℝ => {u | ρ.R u ≤ x ∧ ρ.Q u ≤ y}
  have hm : Monotone A := fun _ _ h _ hu => ⟨hu.1.trans h, hu.2⟩
  have he : (⋃ x, A x) = {u | ρ.Q u ≤ y} := by
    ext u
    exact Set.mem_iUnion.trans ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨ρ.R u, le_rfl, h⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := ρ.law) hm
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

theorem dQ_le_dRect : dQ ρ ν ≤ dRect ρ ν := by
  refine ciSup_le fun y => le_of_tendsto
    ((rectCDF_tendsto ρ y).sub (rectCDF_tendsto ν y)).abs (Eventually.of_forall fun x => ?_)
  unfold dRect
  refine le_ciSup_of_le ?_ x (le_ciSup_of_le ?_ y le_rfl)
  · exact ⟨1, Set.forall_mem_range.mpr fun _ => ciSup_le fun _ => gap_le ρ.law ν.law _ _⟩
  · exact ⟨1, Set.forall_mem_range.mpr fun _ => gap_le ρ.law ν.law _ _⟩

theorem Rule.R_pos_ae (hn : 0 < n) : ∀ᵐ u ∂ρ.law, 0 < ρ.R u := by
  have hp (a : ℝ) : ∀ᵐ x ∂gammaMeasure a (1/2), 0 < x := by
    rw [ae_iff]
    simp only [not_lt]
    change gammaMeasure a (1/2) (Set.Iic 0) = 0
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
      ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hs : Nonempty (Fin ρ.size) := by
    by_contra! he
    have ht := ρ.total
    simp at ht
    exact (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne ht
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (ρ.mass i / 2) (1 / 2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (half_pos (ρ.positive i)) (by norm_num)
  have hu : ∀ᵐ u ∂ρ.law, ∀ i, 0 < u i :=
    ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually (hp (ρ.mass i / 2))
  filter_upwards [hu] with u h
  exact Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

theorem ratio_cdf_eq (hn : 0 < n) (z : ℝ) :
    ρ.cdf (fun r q => q / r) z = ρ.cdf (fun r q => -z * r + 1 * q) 0 := by
  apply measureReal_congr
  filter_upwards [ρ.R_pos_ae hn] with u hu
  rw [div_le_iff₀ hu, one_mul, neg_mul, neg_add_le_iff_le_add, add_zero]

theorem dRatio_le_dProj (hn : 0 < n) : dRatio ρ ν ≤ dProj ρ ν := by
  refine ciSup_le fun z => ?_
  rw [ratio_cdf_eq ρ hn, ratio_cdf_eq ν hn]
  refine le_trans ?_ (dK_le_dProj ρ ν (-z) 1)
  unfold dK
  refine le_ciSup_of_le ?_ 0 le_rfl
  exact ⟨1, Set.forall_mem_range.mpr fun _ => gap_le ρ.law ν.law _ _⟩

def RadialFormula (P : Measure ℝ) : Prop :=
  ∀ x y, ρ.rectCDF x y = ∫ r in Set.Iic x, ρ.cdf (fun a b => b / a) (y / r) ∂P

theorem cdf_gap_le_dK (f : ℝ → ℝ → ℝ) (t : ℝ) :
    |ρ.cdf f t - ν.cdf f t| ≤ dK ρ ν f := by
  unfold dK
  refine le_ciSup_of_le ?_ t le_rfl
  exact ⟨1, Set.forall_mem_range.mpr fun _ => gap_le ρ.law ν.law _ _⟩

private theorem ratio_integrable (P : Measure ℝ) [IsFiniteMeasure P] (y : ℝ) :
    Integrable (fun r => ρ.cdf (fun a b => b / a) (y / r)) P := by
  have hm : Monotone (ρ.cdf (fun a b => b / a)) :=
    fun _ _ h => measureReal_mono fun _ hu => le_trans hu h
  refine Integrable.of_bound (hm.measurable.comp (measurable_const.div measurable_id)).aestronglyMeasurable
    1 (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ρ.cdf _ _ from measureReal_nonneg)]
  exact measureReal_le_one

theorem dRect_le_dRatio_of_radial {P : Measure ℝ} [IsProbabilityMeasure P]
    (hρ : RadialFormula ρ P) (hν : RadialFormula ν P) :
    dRect ρ ν ≤ dRatio ρ ν := by
  refine ciSup_le fun x => ciSup_le fun y => ?_
  rw [hρ, hν, ← integral_sub (ratio_integrable ρ _ _) (ratio_integrable ν _ _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := dRatio ρ ν) (ae_of_all _ fun r => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact cdf_gap_le_dK ρ ν _ _
  · rw [measureReal_restrict_apply_univ]
    exact mul_le_of_le_one_right ((abs_nonneg _).trans (cdf_gap_le_dK ρ ν _ 0)) measureReal_le_one

theorem dRect_le_dProj_of_radial (hn : 0 < n) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hρ : RadialFormula ρ P) (hν : RadialFormula ν P) :
    dRect ρ ν ≤ dProj ρ ν :=
  (dRect_le_dRatio_of_radial ρ ν hρ hν).trans (dRatio_le_dProj ρ ν hn)

@[fun_prop] theorem Rule.measurable_R : Measurable ρ.R := by unfold R; fun_prop
@[fun_prop] theorem Rule.measurable_Q : Measurable ρ.Q := by unfold Q; fun_prop
@[fun_prop] theorem Rule.measurable_D : Measurable ρ.D :=
  ρ.measurable_Q.div ρ.measurable_R

/-- Joint factorization including the identification of the radial marginal. -/
def RadialProduct (P : Measure ℝ) : Prop :=
  ρ.law.map (fun u => (ρ.R u, ρ.D u)) = P.prod (ρ.law.map ρ.D)

theorem radialFormula_of_product (hn : 0 < n) {P : Measure ℝ} [IsProbabilityMeasure P]
    (h : RadialProduct ρ P) : RadialFormula ρ P := by
  intro x y
  let E := {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y / p.1}
  have he : MeasurableSet E := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd (measurable_const.div measurable_fst))
  have hj : ρ.rectCDF x y = (P.prod (ρ.law.map ρ.D)).real E := by
    unfold RadialProduct at h
    rw [← h, measureReal_def, Measure.map_apply (ρ.measurable_R.prodMk ρ.measurable_D) he]
    apply measureReal_congr
    filter_upwards [ρ.R_pos_ae hn] with u hu
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Rule.D, div_le_div_iff_of_pos_right hu]
  rw [hj, ← integral_indicator_one he, integral_prod (E.indicator (1 : ℝ × ℝ → ℝ)) (by exact (integrable_const (1 : ℝ)).indicator he),
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  by_cases hr : r ≤ x
  · rw [Set.indicator_of_mem (show r ∈ Set.Iic x from hr)]
    have hf : (fun d => E.indicator (1 : ℝ × ℝ → ℝ) (r, d)) =
        (Set.Iic (y / r)).indicator 1 := by
      ext d
      simp [E, Set.indicator, hr]
    dsimp only
    rw [hf, integral_indicator_one measurableSet_Iic, measureReal_def,
      Measure.map_apply ρ.measurable_D measurableSet_Iic]
    rfl
  · simp [E, Set.indicator, hr]

private theorem gamma_integral {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure a (1/2)) = ∫ x, gammaPDFReal a (1/2) x * f x := by
  have hd : gammaPDF a (1/2) = fun x => ENNReal.ofReal (gammaPDFReal a (1/2) x) := rfl
  rw [gammaMeasure, hd, integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal a (1/2)).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha (by norm_num : (0 : ℝ) < 1/2) _),
    smul_eq_mul]

theorem gamma_scale {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ x, Real.exp ((1-c)/2*x) * f x ∂gammaMeasure a (1/2)) =
      c⁻¹ ^ a * ∫ x, f (c⁻¹ * x) ∂gammaMeasure a (1/2) := by
  rw [gamma_integral ha, gamma_integral ha]
  let g := fun x => gammaPDFReal a (1/2) x * f (c⁻¹ * x)
  have hg : ∀ x, gammaPDFReal a (1/2) x * (Real.exp ((1-c)/2*x) * f x) =
      (c⁻¹ ^ a * c) * g (c*x) := by
    intro x
    dsimp [g]
    rw [inv_mul_cancel_left₀ hc.ne']
    by_cases hx : 0 ≤ x
    · rw [gammaPDFReal, gammaPDFReal, ite_eq_left hx, ite_eq_left (mul_nonneg hc.le hx),
        Real.mul_rpow hc.le hx, Real.rpow_sub_one hc.ne', Real.inv_rpow hc.le,
        ← mul_assoc, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      rw [show -(1 / 2 * x) + (1 - c) / 2 * x = -(1 / 2 * (c * x)) by ring]
      have hca := (Real.rpow_pos_of_pos hc a).ne'
      field_simp
    · simp [gammaPDFReal, hx, not_le.mpr (mul_neg_of_pos_of_neg hc (not_le.mp hx))]
  simp_rw [hg]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel_right₀ hc.ne']

private theorem box_scale {c : ℝ} (hc : 0 < c) (s : Fin ρ.size → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) :
    (∫ u, (Set.univ.pi s).indicator (fun v => Real.exp ((1-c)/2 * ρ.R v)) u ∂ρ.law) =
      c⁻¹ ^ ((n : ℝ)/2) * ρ.law.real ((fun u i => c⁻¹ * u i) ⁻¹' Set.univ.pi s) := by
  classical
  let μ := fun i => gammaMeasure (ρ.mass i / 2) (1/2)
  let _ : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i => isProbabilityMeasure_gammaMeasure (half_pos (ρ.positive i)) (by norm_num)
  have hi (g : ℝ → ℝ) (u : Fin ρ.size → ℝ) :
      (Set.univ.pi s).indicator (1 : (Fin ρ.size → ℝ) → ℝ) (fun i => g (u i)) =
        ∏ i, (s i).indicator (1 : ℝ → ℝ) (g (u i)) := by
    by_cases h : ∀ i, g (u i) ∈ s i
    · simp [Set.indicator, Set.mem_pi, h]
    · have h' := h
      push Not at h'
      obtain ⟨i, hi⟩ := h'
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
      simp [Set.indicator, Set.mem_pi, h]
  have hp (u : Fin ρ.size → ℝ) :
      (Set.univ.pi s).indicator (fun v => Real.exp ((1-c)/2 * ρ.R v)) u =
        ∏ i, (Real.exp ((1-c)/2 * u i) * (s i).indicator 1 (u i)) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← hi (fun x => x) u]
    by_cases h : u ∈ Set.univ.pi s <;> simp [Set.indicator, h, Rule.R]
  rw [← integral_indicator_one ((MeasurableSet.univ_pi hs).preimage
    (show Measurable (fun (u : Fin ρ.size → ℝ) i => c⁻¹ * u i) by fun_prop))]
  change _ = _ * ∫ u, (Set.univ.pi s).indicator (1 : (Fin ρ.size → ℝ) → ℝ)
    (fun i => c⁻¹ * u i) ∂ρ.law
  simp_rw [hp, hi (fun x => c⁻¹ * x)]
  rw [Rule.law, integral_fintype_prod_eq_prod (fun i x =>
    Real.exp ((1-c)/2*x) * (s i).indicator 1 x),
    integral_fintype_prod_eq_prod (fun i x => (s i).indicator (1 : ℝ → ℝ) (c⁻¹*x))]
  simp_rw [gamma_scale (half_pos (ρ.positive _)) hc]
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_nonneg (inv_nonneg.mpr hc.le),
    ← Finset.sum_div, ρ.total]
  exact fun i _ => (half_pos (ρ.positive i)).le

open MeasurableSpace
private theorem scale_set {c : ℝ} (hc : 0 < c) (A : Set (Fin ρ.size → ℝ))
    (hA : MeasurableSet A) :
    (∫ u in A, Real.exp ((1-c)/2 * ρ.R u) ∂ρ.law) =
      c⁻¹ ^ ((n : ℝ)/2) * ρ.law.real ((fun u i => c⁻¹ * u i) ⁻¹' A) := by
  let f := fun u => Real.exp ((1-c)/2 * ρ.R u)
  let g := fun (u : Fin ρ.size → ℝ) i => c⁻¹ * u i
  let b := c⁻¹ ^ ((n : ℝ)/2)
  have hb : 0 < b := Real.rpow_pos_of_pos (inv_pos.mpr hc) _
  have hg : Measurable g := by unfold g; fun_prop
  have hi : Integrable f ρ.law := by
    by_contra h
    have he := box_scale ρ hc (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    simp only [Set.pi_univ, Set.indicator_univ, Set.preimage_univ, probReal_univ, mul_one] at he
    exact hb.ne ((integral_undef h).symm.trans he)
  let M := ρ.law.withDensity (fun u => ENNReal.ofReal (f u))
  let N := ENNReal.ofReal b • ρ.law.map g
  have hm (s) (hs : MeasurableSet s) :
      M s = ENNReal.ofReal (∫ u in s, f u ∂ρ.law) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact withDensity_apply _ hs
  have hn (s) (hs : MeasurableSet s) :
      N s = ENNReal.ofReal (b * ρ.law.real (g ⁻¹' s)) := by
    unfold N
    rw [smul_apply, smul_eq_mul, Measure.map_apply hg hs,
      ENNReal.ofReal_mul hb.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have he (s : Fin ρ.size → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
      M (Set.univ.pi s) = N (Set.univ.pi s) := by
    rw [hm _ (.univ_pi hs), hn _ (.univ_pi hs), ← integral_indicator (.univ_pi hs)]
    exact congrArg ENNReal.ofReal (box_scale ρ hc s hs)
  have hMN : M = N := by
    let _ : IsFiniteMeasure M := isFiniteMeasure_withDensity_ofReal hi.2
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact he s fun i => hs i (Set.mem_univ _)
    · simpa using he (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  have h := congrArg (fun p : Measure (Fin ρ.size → ℝ) => p A) hMN
  rw [hm A hA, hn A hA] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)
    (mul_nonneg hb.le measureReal_nonneg)).mp h

private theorem mgf_unique (μ η : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hμ : ∀ t < (1:ℝ)/2, Integrable (fun x : ℝ => Real.exp (t*x)) μ)
    (hη : ∀ t < (1:ℝ)/2, Integrable (fun x : ℝ => Real.exp (t*x)) η)
    (he : ∀ t < (1:ℝ)/2, mgf id μ t = mgf id η t) : μ = η := by
  let S := {z : ℂ | z.re < 1/2}
  have hS : IsPreconnected S :=
    ((convex_Iio ((1:ℝ)/2)).linear_preimage Complex.reLm).isPreconnected
  have ha (P : Measure ℝ) (hp : ∀ t < (1:ℝ)/2, Integrable (fun x : ℝ => Real.exp (t*x)) P) :
      AnalyticOnNhd ℂ (complexMGF id P) S := by
    apply analyticOnNhd_complexMGF.mono
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (gt_mem_nhds (show z.re < 1/2 from hz))
      (fun t ht => hp t ht))
  have h : Set.EqOn (complexMGF id μ) (complexMGF id η) S := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (ha μ hμ) (ha η hη) hS
      (z₀ := 0) (by simp [S]) ?_
    have hr : ∃ᶠ t : ℝ in 𝓝[≠] 0, complexMGF id μ t = complexMGF id η t := by
      apply Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht
      rw [complexMGF_ofReal, complexMGF_ofReal, he t ht]
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨xs, hx, hxs⟩ := hr
    refine ⟨fun i => (xs i : ℂ), ?_, hxs⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hx.1, by simpa using hx.2⟩
  apply Measure.ext_of_charFun
  ext1 t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact h (by simp [S])

theorem gamma_mgf {a t : ℝ} (ha : 0 < a) (ht : t < 1/2) :
    mgf id (gammaMeasure a (1/2)) t = (1-2*t)⁻¹ ^ a := by
  let _ := isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ) < 1/2)
  have h := gamma_scale ha (by linarith : 0 < 1-2*t) (fun _ => 1)
  simpa only [mgf, id_eq, mul_one, integral_const, probReal_univ, one_smul, show (1-(1-2*t))/2 = t by ring] using h

private theorem ratio_restrict (hn : 0 < n) (B : Set ℝ) (hB : MeasurableSet B) :
    (ρ.law.restrict (ρ.D ⁻¹' B)).map ρ.R =
      ρ.law (ρ.D ⁻¹' B) • gammaMeasure ((n : ℝ)/2) (1/2) := by
  let A := ρ.D ⁻¹' B
  have hA := ρ.measurable_D hB
  have ha : 0 < (n : ℝ)/2 := half_pos (Nat.cast_pos.mpr hn)
  let _ := isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ) < 1/2)
  by_cases hz : ρ.law A = 0
  · rw [Measure.restrict_eq_zero.mpr hz, Measure.map_zero, hz, zero_smul]
  have hp : 0 < ρ.law.real A := ENNReal.toReal_pos hz (measure_ne_top _ _)
  let M := (ρ.law.restrict A).map ρ.R
  let N := ρ.law A • gammaMeasure ((n : ℝ)/2) (1/2)
  let _ : IsFiniteMeasure N := by unfold N; exact Measure.smul_finite _ (measure_ne_top _ _)
  have hm (t : ℝ) (ht : t < 1/2) :
      mgf id M t = (1-2*t)⁻¹ ^ ((n:ℝ)/2) * ρ.law.real A := by
    unfold mgf M
    rw [integral_map ρ.measurable_R.aemeasurable (by fun_prop)]
    have hc : 0 < 1-2*t := by linarith
    have hs : (fun (u : Fin ρ.size → ℝ) i => (1-2*t)⁻¹ * u i) ⁻¹' A = A := by
      ext u
      have hd : ρ.D (fun i => (1-2*t)⁻¹ * u i) = ρ.D u := by
        simp only [Rule.D, Rule.R, Rule.Q, mul_left_comm (ρ.node _) ((1-2*t)⁻¹),
          ← Finset.mul_sum, mul_div_mul_left _ _ (inv_ne_zero hc.ne')]
      simp [A, hd]
    have h := scale_set ρ hc A hA
    rw [hs, show (1-(1-2*t))/2 = t by ring] at h
    exact h
  have hN (t : ℝ) (ht : t < 1/2) : mgf id N t = mgf id M t := by
    rw [hm t ht, mul_comm, ← gamma_mgf ha ht]
    unfold N mgf
    rw [integral_smul_measure]
    rfl
  have hi (t : ℝ) (ht : t < 1/2) : mgf id M t ≠ 0 := by
    rw [hm t ht]
    exact (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) _) hp).ne'
  exact mgf_unique M N (fun t ht => Classical.byContradiction fun h => hi t ht (integral_undef h))
    (fun t ht => Classical.byContradiction fun h => hi t ht ((hN t ht).symm.trans (integral_undef h)))
    (fun t ht => (hN t ht).symm)
theorem gamma_radial_product (hn : 0 < n) :
    RadialProduct ρ (gammaMeasure ((n : ℝ)/2) (1/2)) := by
  let _ := isProbabilityMeasure_gammaMeasure (half_pos (Nat.cast_pos.mpr hn : (0:ℝ) < n))
    (by norm_num : (0:ℝ) < 1/2)
  unfold RadialProduct
  symm
  apply Measure.prod_eq
  intro S B hS hB
  rw [Measure.map_apply (ρ.measurable_R.prodMk ρ.measurable_D) (hS.prod hB),
    Measure.map_apply ρ.measurable_D hB, mul_comm, ← smul_eq_mul, ← smul_apply,
    ← ratio_restrict ρ hn B hB, Measure.map_apply ρ.measurable_R hS,
    Measure.restrict_apply (ρ.measurable_R hS)]
  rfl

theorem exists_common_radial (hn : 0 < n) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ RadialFormula ρ P ∧ RadialFormula ν P := by
  let P := gammaMeasure ((n : ℝ)/2) (1/2)
  let hp : IsProbabilityMeasure P :=
    isProbabilityMeasure_gammaMeasure (half_pos (Nat.cast_pos.mpr hn)) (by norm_num)
  exact ⟨P, hp, radialFormula_of_product ρ hn (gamma_radial_product ρ hn),
    radialFormula_of_product ν hn (gamma_radial_product ν hn)⟩

theorem dRect_le_dProj (hn : 0 < n) : dRect ρ ν ≤ dProj ρ ν := by
  obtain ⟨P, _, hρ, hν⟩ := exists_common_radial ρ ν hn
  exact dRect_le_dProj_of_radial ρ ν hn hρ hν


theorem dRect_le_dRatio (hn : 0 < n) : dRect ρ ν ≤ dRatio ρ ν := by
  obtain ⟨P, _, hρ, hν⟩ := exists_common_radial ρ ν hn
  exact dRect_le_dRatio_of_radial ρ ν hρ hν

theorem Rule.law_R (hn : 0 < n) :
    ρ.law.map ρ.R = gammaMeasure ((n:ℝ)/2) (1/2) := by
  simpa using ratio_restrict ρ hn Set.univ MeasurableSet.univ

theorem Rule.indep_R_D (hn : 0 < n) : IndepFun ρ.R ρ.D ρ.law := by
  rw [indepFun_iff_map_prod_eq_prod_map_map ρ.measurable_R.aemeasurable
    ρ.measurable_D.aemeasurable, ρ.law_R hn]
  exact gamma_radial_product ρ hn

theorem gaussian_square :
    (gaussianReal 0 1).map (fun x => x ^ 2) = gammaMeasure (1/2) (1/2) := by
  let M := (gaussianReal 0 1).map (fun x => x ^ 2)
  let N := gammaMeasure (1/2) (1/2)
  let _ : IsProbabilityMeasure N := isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have he (t : ℝ) (ht : t < 1/2) : mgf id M t = mgf id N t := by
    unfold N
    rw [gamma_mgf (by norm_num) ht]
    unfold mgf M
    rw [integral_map (by fun_prop) (by fun_prop),
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, id_eq,
      mul_assoc, ← Real.exp_add, show ∀ x : ℝ, -(x^2)/2 + t*x^2 = -(1/2-t)*x^2 by intro; ring]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    have hp := Real.pi_pos
    have ht' : 0 < 1 - 2*t := by linarith
    field_simp
  have hi (t : ℝ) (ht : t < 1/2) : mgf id N t ≠ 0 := by
    unfold N
    rw [gamma_mgf (by norm_num) ht]
    exact (Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) _).ne'
  exact mgf_unique M N
    (fun t ht => Classical.byContradiction fun h =>
      hi t ht ((he t ht).symm.trans (integral_undef h)))
    (fun t ht => Classical.byContradiction fun h => hi t ht (integral_undef h)) he

theorem Input.square_law (μ : Input κ n) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun u i => (u i)^2) = μ.rule.law := by
  erw [Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1) (f := fun _ x => x^2) (fun _ => by fun_prop)]
  simp_rw [gaussian_square]
  rfl

theorem Input.gaussian_joint (μ : Input κ n) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun u => (∑ i, (u i)^2, ∑ i, μ.node i * (u i)^2)) =
    μ.rule.law.map (fun u => (μ.rule.R u, μ.rule.Q u)) := by
  erw [← μ.square_law, Measure.map_map (μ.rule.measurable_R.prodMk μ.rule.measurable_Q)
    (by fun_prop)]
  rfl

end Spectral
#print axioms Spectral.Input.gaussian_joint
#print axioms Spectral.gamma_radial_product
#print axioms Spectral.Rule.law_R
#print axioms Spectral.dQ_le_dRect
#print axioms Spectral.dRect_le_dRatio
#print axioms Spectral.dRatio_le_dProj
#print axioms Spectral.dRect_le_dProj
#print axioms Spectral.Rule.indep_R_D
#print axioms Spectral.gaussian_square
#print axioms Spectral.exists_common_radial
#print axioms Spectral.dQ_le_dProj
