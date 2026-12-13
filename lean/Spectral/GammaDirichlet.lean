module

public import Spectral.Distances

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace Spectral.Dirichlet

variable {k : ℕ}
abbrev Vec (k : ℕ) := Fin k → ℝ
def radius (u : Vec k) := ∑ i, u i
def proportions (u : Vec k) : Vec k := fun i => u i / radius u
def fill (v : Vec k) : Vec (k+1) := Fin.snoc v (1 - radius v)
def simplex (k : ℕ) := {v : Vec k | ∀ i, 0 < fill v i}
def cone (k : ℕ) := {u : Vec k | ∀ i, 0 < u i}
def expand (p : ℝ × Vec k) : Vec (k+1) := p.1 • fill p.2
def split (u : Vec (k+1)) : ℝ × Vec k :=
  (radius u, fun i => proportions u i.castSucc)

@[simp] theorem fill_cast (v : Vec k) (i : Fin k) : fill v i.castSucc = v i := by
  simp [fill]
@[simp] theorem fill_last (v : Vec k) : fill v (Fin.last k) = 1 - radius v := by
  simp [fill]
@[simp] theorem radius_fill (v : Vec k) : radius (fill v) = 1 := by
  unfold radius
  rw [Fin.sum_univ_castSucc]
  simp [radius]
@[simp] theorem radius_expand (p : ℝ × Vec k) : radius (expand p) = p.1 := by
  simp [expand, radius, ← Finset.mul_sum, show ∑ i, fill p.2 i = 1 from radius_fill _]

@[fun_prop] theorem measurable_radius : Measurable (@radius k) := by unfold radius; fun_prop
@[fun_prop] theorem measurable_proportions : Measurable (@proportions k) := by
  unfold proportions; fun_prop
@[fun_prop] theorem measurable_fill : Measurable (@fill k) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.lastCases <;> simp <;> fun_prop
@[fun_prop] theorem measurable_expand : Measurable (@expand k) := by unfold expand; fun_prop
@[fun_prop] theorem measurable_split : Measurable (@split k) := by unfold split; fun_prop

theorem measurable_cone : MeasurableSet (cone k) := by
  simp only [cone, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
theorem measurable_simplex : MeasurableSet (simplex k) := measurable_fill measurable_cone

theorem radius_pos {u : Vec (k+1)} (h : u ∈ cone (k+1)) : 0 < radius u :=
  Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

theorem fill_split {u : Vec (k+1)} (h : radius u ≠ 0) :
    fill (split u).2 = proportions u := by
  ext i
  cases i using Fin.lastCases with
  | cast i => simp [split]
  | last =>
    rw [fill_last, sub_eq_iff_eq_add]
    have he : radius (proportions u) = 1 := by
      simp only [radius, proportions, ← Finset.sum_div]
      exact div_self h
    rw [← he, radius, Fin.sum_univ_castSucc, add_comm]
    rfl

theorem expand_split {u : Vec (k+1)} (h : radius u ≠ 0) : expand (split u) = u := by
  unfold expand
  rw [fill_split h]
  ext i
  exact mul_div_cancel₀ (u i) h

theorem split_expand {p : ℝ × Vec k} (h : p.1 ≠ 0) : split (expand p) = p := by
  apply Prod.ext
  · exact radius_expand _
  · ext i
    simp only [split, proportions, radius_expand]
    simp [expand, h]

def shear (p : ℝ × Vec k) : Vec (k+1) := Fin.snoc p.2 (p.1 - radius p.2)

@[fun_prop] theorem measurable_shear : Measurable (@shear k) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.lastCases <;> simp [shear] <;> fun_prop

theorem shear_integral (f : Vec (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f u) = ∫⁻ r : ℝ, ∫⁻ w : Vec k, f (shear (r,w)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  have he : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)).symm
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding f, Measure.volume_eq_prod,
    lintegral_prod_symm (fun a => f (e.symm a)) (hf.comp e.symm.measurable).aemeasurable,
    ← lintegral_prod (fun p => f (shear p)) (hf.comp measurable_shear).aemeasurable,
    lintegral_prod_symm (fun p => f (shear p)) (hf.comp measurable_shear).aemeasurable]
  apply lintegral_congr
  intro w
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_last', shear]
  exact (lintegral_sub_right_eq_self (fun x => f (Fin.snoc w x)) (radius w)).symm

theorem scale_integral {r : ℝ} (hr : 0 < r) (f : Vec k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f w) = ∫⁻ v, ENNReal.ofReal (r^k) * f (r • v) := by
  rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map hf (show Measurable (fun v : Vec k => r • v) by fun_prop),
    Measure.map_addHaar_smul _ hr.ne', lintegral_smul_measure, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, abs_of_pos (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

theorem shear_scale (r : ℝ) (v : Vec k) : shear (r,r • v) = expand (r,v) := by
  ext i
  cases i using Fin.lastCases <;> simp [shear, expand, radius, ← Finset.mul_sum, mul_sub]

theorem expand_mem {r : ℝ} (hr : 0 < r) (v : Vec k) :
    expand (r,v) ∈ cone (k+1) ↔ v ∈ simplex k := by
  simp [expand, cone, simplex, mul_pos_iff_of_pos_left hr]

theorem change_variables (f : Vec (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in cone (k+1), f u) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ v in simplex k, ENNReal.ofReal (r^k) * f (expand (r,v)) := by
  rw [← lintegral_indicator measurable_cone,
    shear_integral _ (hf.indicator measurable_cone), ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr), scale_integral hr (fun w => (cone (k+1)).indicator f (shear (r,w))) ((hf.indicator measurable_cone).comp (measurable_shear.comp (measurable_const.prodMk measurable_id))),
      ← lintegral_indicator measurable_simplex]
    apply lintegral_congr
    intro v
    rw [shear_scale]
    by_cases hv : v ∈ simplex k <;> simp [indicator, expand_mem hr, hv]
  · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr)]
    have h (w : Vec k) : shear (r,w) ∉ cone (k+1) := by
      intro hw
      apply hr
      have he : radius (shear (r,w)) = r := by
        unfold radius
        rw [Fin.sum_univ_castSucc]
        simp [shear, radius]
      exact he ▸ radius_pos hw
    simp [indicator, h]

private theorem pi_integral (f : Fin k → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Vec k, ∏ i, f i (x i)) = ∏ i, ∫⁻ y, f i y := by
  induction k with
  | zero => simp [volume_pi]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
    have he : MeasurePreserving e.symm :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)).symm
    rw [← he.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod]
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_last', Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    rw [← ih (fun i => f i.castSucc) (fun i => hf _), mul_comm]
    simp_rw [mul_comm _ (f (Fin.last k) _)]
    exact lintegral_prod_mul (g := fun x : Vec k => ∏ i : Fin k, f i.castSucc (x i)) (hf (Fin.last k)).aemeasurable (Measurable.aemeasurable (Finset.measurable_prod _ fun i _ => (hf i.castSucc).comp (measurable_pi_apply i)))

def law (a : Vec k) := Measure.pi fun i => gammaMeasure (a i) (1/2)
def density (a u : Vec k) : ℝ≥0∞ := ∏ i, gammaPDF (a i) (1/2) (u i)
@[fun_prop] theorem measurable_gamma (a : ℝ) : Measurable (gammaPDF a (1/2)) :=
  (measurable_gammaPDFReal a (1/2)).ennreal_ofReal

@[fun_prop] theorem measurable_density (a : Vec k) : Measurable (density a) := by
  unfold density; fun_prop

variable {a : Vec k}

theorem law_density (ha : ∀ i, 0 < a i) : law a = volume.withDensity (density a) := by
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) (1/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (by norm_num)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have h (u : Vec k) : (univ.pi s).indicator (density a) u =
      ∏ i, (s i).indicator (gammaPDF (a i) (1/2)) (u i) := by
    by_cases hu : ∀ i, u i ∈ s i
    · simp [indicator, mem_pi, hu, density]
    · have h' := hu
      push Not at h'
      obtain ⟨i, hi⟩ := h'
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]
      simp [indicator, mem_pi, hu]
  simp_rw [h]
  rw [pi_integral _ (fun i => (measurable_gamma _).indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), gammaMeasure,
    withDensity_apply _ (hs i)]

theorem ae_cone (ha : ∀ i, 0 < a i) : ∀ᵐ u ∂law a, u ∈ cone k := by
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) (1/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (by norm_num)
  apply ae_all_iff.mpr
  intro i
  apply Measure.tendsto_eval_ae_ae.eventually
  rw [ae_iff]
  simp only [not_lt]
  change gammaMeasure (a i) (1/2) (Iic 0) = 0
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
    ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact lintegral_gammaPDF_of_nonpos le_rfl


def dirPDF (a : Vec (k+1)) (v : Vec k) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.Gamma (radius a) * ∏ i, fill v i ^ (a i - 1) / Real.Gamma (a i))

@[fun_prop] theorem measurable_dirPDF (a : Vec (k+1)) : Measurable (dirPDF a) := by
  unfold dirPDF; fun_prop

variable {b : Vec (k+1)}

theorem factor (hb : ∀ i, 0 < b i) {r : ℝ} (hr : 0 < r) {v : Vec k} (hv : v ∈ simplex k) :
    ENNReal.ofReal (r ^ k) * density b (expand (r,v)) =
      gammaPDF (radius b) (1/2) r * dirPDF b v := by
  have hG := Real.Gamma_pos_of_pos (radius_pos (u := b) hb)
  have he (i : Fin (k+1)) :
      gammaPDFReal (b i) (1/2) (expand (r,v) i) =
        (1/2:ℝ) ^ b i * r ^ (b i - 1) *
          (fill v i ^ (b i - 1) / Real.Gamma (b i)) *
          Real.exp ((-(1/2:ℝ)*r) * fill v i) := by
    have hi : 0 < fill v i := hv i
    simp only [gammaPDFReal, expand, Pi.smul_apply, smul_eq_mul,
      ite_eq_left (mul_pos hr hi).le, Real.mul_rpow hr.le hi.le]
    rw [show -(1/2 * (r * fill v i)) = -(1/2:ℝ) * r * fill v i by ring]
    ring
  unfold density gammaPDF dirPDF
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gammaPDFReal_nonneg (hb i) (by norm_num) _),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (radius_pos (u := b) hb) (by norm_num) _)]
  congr 1
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 1/2), ← Real.rpow_sum_of_pos hr,
    ← Real.exp_sum, ← Finset.mul_sum, show ∑ i, fill v i = 1 from radius_fill v,
    mul_one, gammaPDFReal, ite_eq_left hr.le, neg_mul, Finset.sum_sub_distrib]
  have hpow : r ^ k * r ^ ((∑ i, b i) - ∑ _ : Fin (k+1), (1:ℝ)) =
      r ^ (radius b - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    simp [radius]
    ring
  change r^k * (((1/2:ℝ) ^ radius b * _) * _ * _) = _
  rw [← mul_assoc, ← mul_assoc, mul_left_comm (r^k), hpow]
  field_simp

def dirLaw (b : Vec (k+1)) : Measure (Vec k) :=
  (volume.restrict (simplex k)).withDensity (dirPDF b)

private theorem gamma_positive (s : ℝ) :
    ∀ᵐ x ∂gammaMeasure s (1/2), x ∈ Ioi (0:ℝ) := by
  rw [ae_iff]
  simp only [mem_Ioi, not_lt]
  change gammaMeasure s (1/2) (Iic 0) = 0
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
    ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact lintegral_gammaPDF_of_nonpos le_rfl

theorem split_integral (hb : ∀ i, 0 < b i) (g : ℝ × Vec k → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ u, g (split u) ∂law b) =
      ∫⁻ r, ∫⁻ v, g (r,v) ∂dirLaw b ∂gammaMeasure (radius b) (1/2) := by
  have hc : (law b).restrict (cone (k+1)) = law b :=
    Measure.restrict_eq_self_of_ae_mem (ae_cone hb)
  have hr : (gammaMeasure (radius b) (1/2)).restrict (Ioi 0) = gammaMeasure (radius b) (1/2) :=
    Measure.restrict_eq_self_of_ae_mem (gamma_positive _)
  have hi : Measurable fun r => ∫⁻ v, g (r,v) ∂dirLaw b := by
    simp_rw [dirLaw, lintegral_withDensity_eq_lintegral_mul _ (measurable_dirPDF _)
      (show Measurable (fun v => g (_, v)) from hg.comp (measurable_const.prodMk measurable_id))]
    apply Measurable.lintegral_prod_right
    exact (measurable_dirPDF b |>.comp measurable_snd).mul hg
  rw [← hc, law_density hb, restrict_withDensity measurable_cone,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_density b)
      (show Measurable (fun u => g (split u)) from hg.comp measurable_split),
    change_variables (density b * fun u => g (split u)) ((measurable_density b).mul (hg.comp measurable_split)),
    ← hr, gammaMeasure, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gamma _) hi]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
  have hr0 : 0 < r := hr'
  simp only [Pi.mul_apply, dirLaw]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_dirPDF _)
      (show Measurable (fun v => g (r, v)) from hg.comp (measurable_const.prodMk measurable_id)),
      ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurable_simplex] with v hv
  simp only [Pi.mul_apply, split_expand (p := (r,v)) hr0.ne', ← mul_assoc, factor hb hr0 hv]

theorem law_probability (ha : ∀ i, 0 < a i) : IsProbabilityMeasure (law a) := by
  let _ : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) (1/2)) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (by norm_num)
  unfold law; infer_instance

theorem dir_probability (hb : ∀ i, 0 < b i) : IsProbabilityMeasure (dirLaw b) := by
  let _ := law_probability hb
  let _ := isProbabilityMeasure_gammaMeasure (radius_pos (u := b) hb) (by norm_num : (0:ℝ) < 1/2)
  have h := split_integral hb (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, one_mul, mul_one] at h
  exact ⟨h.symm⟩

theorem split_law (hb : ∀ i, 0 < b i) :
    (law b).map split = (gammaMeasure (radius b) (1/2)).prod (dirLaw b) := by
  let _ := dir_probability hb
  ext S hS
  rw [Measure.map_apply measurable_split hS, Measure.prod_apply hS]
  have h := split_integral hb (S.indicator 1) (measurable_one.indicator hS)
  have he (r : ℝ) : (fun v => S.indicator (1 : ℝ × Vec k → ℝ≥0∞) (r,v)) =
      (Prod.mk r ⁻¹' S).indicator 1 := rfl
  rw [← lintegral_indicator_one (hS.preimage measurable_split)]
  refine h.trans ?_
  apply lintegral_congr
  intro r
  rw [he r, lintegral_indicator_one (hS.preimage (show Measurable (Prod.mk r) by fun_prop))]

def fullLaw (b : Vec (k+1)) := (dirLaw b).map fill

theorem full_product (hb : ∀ i, 0 < b i) :
    (law b).map (fun u => (radius u, proportions u)) =
      (gammaMeasure (radius b) (1/2)).prod (fullLaw b) := by
  let _ := dir_probability hb
  have he := Measure.map_prod_map (gammaMeasure (radius b) (1/2)) (dirLaw b)
    measurable_id measurable_fill
  rw [Measure.map_id, ← split_law hb, Measure.map_map
    (measurable_id.prodMap measurable_fill) measurable_split] at he
  refine Eq.trans ?_ he.symm
  apply Measure.map_congr
  filter_upwards [ae_cone hb] with u hu
  exact Prod.ext rfl (fill_split (radius_pos hu).ne').symm

theorem proportions_law (hb : ∀ i, 0 < b i) :
    (law b).map proportions = fullLaw b := by
  let _ := dir_probability hb
  let _ := isProbabilityMeasure_gammaMeasure (radius_pos (u := b) hb) (by norm_num : (0:ℝ) < 1/2)
  have h := congrArg (Measure.map Prod.snd) (full_product hb)
  unfold fullLaw at *
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod, measure_univ,
    one_smul] at h
  exact h

theorem radius_law (hb : ∀ i, 0 < b i) :
    (law b).map radius = gammaMeasure (radius b) (1/2) := by
  let _ := dir_probability hb
  have h := congrArg (Measure.map Prod.fst) (split_law hb)
  rw [Measure.map_map measurable_fst measurable_split, Measure.map_fst_prod, measure_univ,
    one_smul] at h
  exact h

theorem indep (hb : ∀ i, 0 < b i) : IndepFun radius proportions (law b) := by
  let _ := law_probability hb
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_radius.aemeasurable
    measurable_proportions.aemeasurable, radius_law hb, proportions_law hb]
  exact full_product hb

theorem singleton (b : Vec 1) (hb : ∀ i, 0 < b i) :
    fullLaw b = Measure.dirac (fun _ => 1) := by
  let _ := law_probability hb
  rw [← proportions_law hb]
  have he : proportions =ᵐ[law b] fun _ _ => (1:ℝ) := by
    filter_upwards [ae_cone hb] with u hu
    ext i
    have hi : 0 < u 0 := hu 0
    simp [proportions, radius, Fin.eq_zero i, hi.ne']
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

end Spectral.Dirichlet
namespace Spectral
open Dirichlet

variable {κ : ℝ} {n : ℕ}

theorem Rule.indep_R_proportions (ρ : Rule κ n) (hn : 0 < n) :
    IndepFun ρ.R proportions ρ.law := by
  rcases ρ with ⟨l, x, m, hx, hm, ht⟩
  cases l with
  | zero =>
    simp at ht
    exact False.elim ((Nat.cast_pos.mpr hn : (0:ℝ) < n).ne ht)
  | succ k => exact indep (b := fun i => m i / 2) fun i => half_pos (hm i)

theorem Rule.indep_R_D_via_simplex (ρ : Rule κ n) (hn : 0 < n) :
    IndepFun ρ.R ρ.D ρ.law := by
  have he : ρ.D = (fun v : Vec ρ.size => ∑ i, ρ.node i * v i) ∘ proportions := by
    ext u
    simp [D, Q, R, proportions, radius, Finset.sum_div, mul_div_assoc]
  rw [he]
  exact (ρ.indep_R_proportions hn).comp measurable_id (by fun_prop)

theorem Rule.law_R_via_simplex (ρ : Rule κ n) (hn : 0 < n) :
    ρ.law.map ρ.R = gammaMeasure ((n:ℝ)/2) (1/2) := by
  rcases ρ with ⟨l, x, m, hx, hm, ht⟩
  cases l with
  | zero =>
    simp at ht
    exact False.elim ((Nat.cast_pos.mpr hn : (0:ℝ) < n).ne ht)
  | succ k =>
    have h := radius_law (b := fun i => m i / 2) fun i => half_pos (hm i)
    have he : radius (fun i => m i / 2) = (n:ℝ)/2 := by
      unfold radius
      rw [← Finset.sum_div, ht]
    rw [he] at h
    exact h

theorem radialFormula_via_simplex (ρ : Rule κ n) (hn : 0 < n) :
    RadialFormula ρ (gammaMeasure ((n:ℝ)/2) (1/2)) := by
  let _ := isProbabilityMeasure_gammaMeasure (half_pos (Nat.cast_pos.mpr hn : (0:ℝ) < n))
    (by norm_num : (0:ℝ) < 1/2)
  apply radialFormula_of_product ρ hn
  unfold RadialProduct
  rw [(ρ.indep_R_D_via_simplex hn).map_prod_eq_prod_map_map ρ.measurable_R.aemeasurable
    ρ.measurable_D.aemeasurable, ρ.law_R_via_simplex hn]

end Spectral

namespace Spectral.Dirichlet
variable {k : ℕ}

/-- Columns are the free simplex coordinates followed by the radius. -/
def jac (r : ℝ) (v : Vec k) : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0
    (Matrix.of fun _ : Unit => fun _ : Fin k => (-1 : ℝ)) 1 *
  Matrix.fromBlocks (r • (1 : Matrix (Fin k) (Fin k) ℝ))
    (Matrix.of fun i : Fin k => fun _ : Unit => v i) 0 1

theorem abs_jac {r : ℝ} (hr : 0 < r) (v : Vec k) : |(jac r v).det| = r^k := by
  rw [jac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul]
  simp [abs_of_pos hr]

def vary (r : ℝ) (v : Vec k) (j : Fin k ⊕ Unit) (t : ℝ) : ℝ × Vec k :=
  Sum.elim (fun i => (r, fun l => v l + if l = i then t else 0)) (fun _ => (r+t,v)) j

def coord : Fin k ⊕ Unit → Fin (k+1) := Sum.elim Fin.castSucc (fun _ => Fin.last k)

theorem jac_entry (r : ℝ) (v : Vec k) (i j : Fin k ⊕ Unit) :
    HasDerivAt (fun t => expand (vary r v j t) (coord i)) (jac r v i j) 0 := by
  cases i <;> cases j <;>
    simp [coord, vary, jac,
      Matrix.mul_apply, expand, radius, Matrix.one_apply, Finset.sum_add_distrib]
  · rename_i i j
    by_cases hij : i = j
    · simpa [hij] using ((hasDerivAt_id' (0:ℝ)).const_add (v j)).const_mul r
    · simp [hij, hasDerivAt_const]
  · rename_i i _
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add r).mul_const (v i)
  · simpa using (((hasDerivAt_id' (0:ℝ)).const_add (∑ i, v i)).const_sub 1).const_mul r
  · simpa [sub_eq_neg_add] using ((hasDerivAt_id' (0:ℝ)).const_add r).mul_const (1 - ∑ i, v i)

theorem split_mem {u : Vec (k+1)} (hu : u ∈ cone (k+1)) :
    split u ∈ Ioi (0:ℝ) ×ˢ simplex k := by
  refine ⟨radius_pos hu, fun i => ?_⟩
  rw [fill_split (radius_pos hu).ne']
  exact div_pos (hu i) (radius_pos hu)

theorem dir_ae_simplex (b : Vec (k+1)) : ∀ᵐ v ∂dirLaw b, v ∈ simplex k :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurable_simplex)
end Spectral.Dirichlet

#print axioms Spectral.Dirichlet.jac_entry
#print axioms Spectral.Dirichlet.abs_jac
#print axioms Spectral.Dirichlet.change_variables
#print axioms Spectral.Dirichlet.dir_probability
#print axioms Spectral.Dirichlet.full_product
#print axioms Spectral.Dirichlet.indep
#print axioms Spectral.Dirichlet.singleton
#print axioms Spectral.Dirichlet.dir_ae_simplex
#print axioms Spectral.Rule.indep_R_D_via_simplex
#print axioms Spectral.radialFormula_via_simplex
