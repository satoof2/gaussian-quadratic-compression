module
public import Spectral.Model
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section
open MeasureTheory Set
namespace Spectral

private theorem majorant {f : ℝ → ℝ} {c b : ℝ} {n : ℕ}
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
theorem lowFrequencyIntegral {L K : ℝ → ℂ} {r : ℕ} {M : ℝ}
    (hr : 0 < r) (_hM : 0 ≤ M)
    (hz : L 0 = K 0)
    (hc : ContinuousOn L (Icc 0 1)) (hk : ContinuousOn K (Icc 0 1))
    (hre : ∀ s ∈ Icc (0 : ℝ) 1, (L s).re ≤ 0 ∧ (K s).re ≤ 0)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d : ℂ,
      HasDerivAt (fun t => L t - K t) d s ∧ s * ‖d‖ ≤ M * s^(2*r)) :
    (∫ s in (0 : ℝ)..1, ‖Complex.exp (L s) - Complex.exp (K s)‖ / s)
      ≤ M / (4 * (r : ℝ)^2) := by
  let F := fun t => L t - K t
  have hn : 0 < 2*r := by omega
  have hb (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ‖deriv F s‖ ≤ M * s^(2*r-1) := by
    obtain ⟨d, h, e⟩ := hd s hs
    rw [show deriv F s = d from h.deriv]
    apply le_of_mul_le_mul_left _ hs.1
    rwa [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn]
  refine (majorant (f := fun t => ‖Complex.exp (L t) - Complex.exp (K t)‖ / t)
    (c := M / (2*r : ℕ)) (fun t ht => div_nonneg (norm_nonneg _) ht.1.le)
    zero_le_one hn ?_).trans ?_
  swap
  · push_cast
    apply le_of_eq
    ring
  intro s hs
  have sub : Ioo 0 s ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right hs.2.le
  have hi : IntervalIntegrable (deriv F) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le]
    have hg : IntegrableOn (fun t : ℝ => M * t^(2*r-1)) (Ioo 0 s) volume :=
      ((continuous_const (y := M)).mul (continuous_id'.pow (2*r-1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact Integrable.mono' hg (measurable_deriv F).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hb t (sub ht))
  have he : (∫ t in (0:ℝ)..s, deriv F t) = F s - F 0 := by
    refine intervalIntegral.integral_deriv_eq_sub_uIoo ?_ ?_ hi
    · rw [uIcc_of_le hs.1.le]
      exact (hc.sub hk).mono (Icc_subset_Icc_right hs.2.le)
    rw [uIoo_of_le hs.1.le]
    intro t ht
    obtain ⟨_, h, _⟩ := hd t (sub ht)
    exact h.differentiableAt
  have h := (intervalIntegral.norm_integral_le_integral_norm (f := deriv F)
    (μ := volume) hs.1.le).trans (majorant (fun t _ => norm_nonneg _) hs.1.le hn
      (fun t ht => hb t (sub ht)))
  rw [he, show F 0 = 0 from sub_eq_zero.mpr hz, sub_zero] at h
  obtain ⟨hl, hu⟩ := hre s ⟨hs.1.le, hs.2.le⟩
  have hex := (convex_halfSpace_le Complex.reLm.isLinear 0).norm_image_sub_le_of_norm_deriv_le
    (f := Complex.exp) (C := 1) (fun z _ => (Complex.hasDerivAt_exp z).differentiableAt)
    (fun z hz' => by rw [(Complex.hasDerivAt_exp z).deriv, Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz')
    (x := K s) (y := L s) hu hl
  rw [one_mul] at hex
  apply (div_le_iff₀ hs.1).mpr
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_mul_eq_mul_div]
  exact hex.trans h

namespace Moment
open Finset Real
variable {n q : ℕ}

def energy (x : Fin n → ℝ) := ∑ i, log (1 + x i ^ 2)
def far (x : Fin n → ℝ) := univ.filter fun i => 1/2 < |x i|
def order (q : ℕ) (x : Fin n → ℝ) := q - 1 - (far x).card

theorem split {u : Fin n → ℝ} (hu : ∃ i, u i ≠ 0) {A : ℝ} (ha : 0 < A) :
    ∃! T : ℝ, 0 < T ∧ energy (fun i => T * u i) = A := by
  obtain ⟨j,hj⟩ := hu
  let f := fun T : ℝ => energy (fun i => T * u i)
  have mono : StrictMonoOn f (Ici 0) := by
    intro a ha' b _ hab
    change 0 ≤ a at ha'
    have h := pow_lt_pow_left₀ hab ha' (by decide : 2 ≠ 0)
    apply sum_lt_sum
    · intro i _
      apply log_le_log (by positivity)
      simp only [mul_pow]
      gcongr
    refine ⟨j, mem_univ _, log_lt_log (by positivity) ?_⟩
    simp only [mul_pow]
    exact add_lt_add_right (mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hj)) _
  let b := exp A / |u j|
  have bp : 0 < b := div_pos (exp_pos _) (abs_pos.mpr hj)
  have hb : A ≤ f b := by
    refine le_trans ?_ (single_le_sum (f := fun i => log (1 + (b*u i)^2))
      (fun i _ => log_nonneg (by nlinarith [sq_nonneg (b*u i)])) (mem_univ j))
    nth_rw 1 [← log_exp A]
    apply log_le_log (exp_pos _)
    rw [← sq_abs, abs_mul, abs_of_pos bp, show b * |u j| = exp A from div_mul_cancel₀ _ (abs_ne_zero.mpr hj)]
    nlinarith [sq_nonneg (exp A - 1)]
  have hc : Continuous f := by
    unfold f energy
    exact continuous_finsetSum _ fun i _ => Continuous.log (by fun_prop) (fun t => by positivity)
  have hz : f 0 = 0 := by simp [f, energy]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc bp.le hc.continuousOn
    (show A ∈ Icc (f 0) (f b) from ⟨hz.symm ▸ ha.le, hb⟩)
  have tp := ht.1.lt_of_ne (fun h => ha.ne (hz.symm.trans ((congrArg f h).trans he)))
  exact ⟨t, ⟨tp,he⟩, fun y hy => mono.injOn hy.1.le tp.le (hy.2.trans he.symm)⟩

theorem far_lt {x : Fin n → ℝ} (hq : 16 ≤ q)
    (hx : energy x = q * log (5/4) / 2) : 2 * (far x).card < q := by
  have hp : 0 < log (5/4) := log_pos (by norm_num)
  by_cases he : (far x).Nonempty
  · have h := sum_lt_sum_of_nonempty (f := fun _ => log (5/4))
      (g := fun i => log (1 + x i ^ 2)) he (by
        intro i hi
        have hi' := (mem_filter.mp hi).2
        apply log_lt_log (by norm_num)
        nlinarith [sq_abs (x i)])
    rw [sum_const, nsmul_eq_mul] at h
    have h' := h.trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => log_nonneg (by nlinarith [sq_nonneg (x i)])))
    unfold energy at hx
    rw [hx] at h'
    have e : (2:ℝ) * (far x).card < q := lt_of_mul_lt_mul_right (by linarith) hp.le
    exact_mod_cast e
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
  omega

def P (x : Fin n → ℝ) (r : ℕ) (t : ℝ) :=
  t^r * ∏ i ∈ far x, (t - x i) / √(1 + x i ^ 2)

def mass (x : Fin n → ℝ) (r : ℕ) := ∑ i, P x r (x i) ^ 2

theorem P_sq (x : Fin n → ℝ) (r : ℕ) (t : ℝ) :
    P x r t ^ 2 = (t^2)^r * ∏ i ∈ far x, (t - x i)^2 / (1 + x i ^ 2) := by
  rw [P, mul_pow, ← Finset.prod_pow, ← pow_mul, mul_comm r, pow_mul]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [div_pow, sq_sqrt (by positivity)]

theorem mass_le (x : Fin n → ℝ) {r : ℕ} (hr : 0 < r) :
    mass x r ≤ (1/4:ℝ)^(r-1) * (5/4:ℝ)^(far x).card * (5/4) * energy x := by
  unfold mass energy
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hl := log_nonneg (show 1 ≤ 1 + x i ^ 2 by nlinarith [sq_nonneg (x i)])
  rw [P_sq]
  by_cases hi : i ∈ far x
  · rw [prod_eq_zero hi (by simp), mul_zero]
    positivity
  have e : |x i| ≤ 1/2 := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ht : x i ^ 2 ≤ 1/4 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have hlog : x i ^ 2 ≤ 5/4 * log (1 + x i ^ 2) := by
    have hp : 0 < 1 + x i ^ 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hp.le
    rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hh
    nlinarith
  have hp : (x i ^ 2)^r ≤ (1/4:ℝ)^(r-1) * (5/4 * log (1+x i^2)) := by
    calc
      _ = (x i ^ 2)^(r-1) * x i ^ 2 := by rw [← pow_succ, Nat.sub_add_cancel hr]
      _ ≤ _ := by gcongr
  have hf : (∏ j ∈ far x, (x i - x j)^2 / (1 + x j ^ 2)) ≤ (5/4:ℝ)^(far x).card := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro j _
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (1+x i*x j), mul_le_mul_of_nonneg_right ht (sq_nonneg (x j))]
  exact (mul_le_mul hp hf (by positivity) (by positivity)).trans_eq (by ring)

theorem mass_bound {x : Fin n → ℝ} {r : ℕ} (hr : 0 < r)
    (he : r + (far x).card + 1 = q) (hf : 2 * (far x).card < q) :
    mass x r ≤ 20 * energy x * (5/16:ℝ)^((q:ℝ)/2) := by
  have ha : 0 ≤ energy x := sum_nonneg fun i _ => log_nonneg (by nlinarith [sq_nonneg (x i)])
  have h1 : (1/4:ℝ)^(r-1) ≤ 16 * (1/4:ℝ)^((q:ℝ)/2) := by
    have h : (q:ℝ) ≤ 2*((r-1:ℕ):ℝ)+4 := by exact_mod_cast (show q ≤ 2*(r-1)+4 by omega)
    rw [← Real.rpow_natCast]
    apply le_trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show (q:ℝ)/2 - 2 ≤ ((r-1:ℕ):ℝ) by linarith))
    rw [Real.rpow_sub (by norm_num), Real.rpow_two]
    exact le_of_eq (by ring)
  have h2 : (5/4:ℝ)^(far x).card ≤ (5/4:ℝ)^((q:ℝ)/2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (2:ℝ)*(far x).card < q := by exact_mod_cast hf
    linarith
  refine (mass_le x hr).trans ?_
  rw [show (5/16:ℝ) = 1/4 * (5/4) by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 5/4)) ha).trans_eq (by ring)

open Polynomial
open Complex (I)
variable {κ : ℝ} {μ : Input κ n} {ν : Rule κ n} {d : ℕ}

def avg (ρ : Rule κ n) (f : ℝ → ℂ) : ℂ := ∑ i, (ρ.mass i : ℂ) * f (ρ.node i)

theorem avg_poly (hm : Matches μ ν d) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    avg μ.rule (fun t => p.eval t) = avg ν (fun t => p.eval t) := by
  refine Polynomial.induction_with_natDegree_le (fun p =>
    avg μ.rule (fun t => p.eval t) = avg ν (fun t => p.eval t)) d ?_ ?_ ?_ p hp
  · simp [avg]
  · intro j c _ hj
    have h := congrArg Complex.ofReal (hm j hj)
    simp only [Rule.moment, Rule.sum, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] at h
    simpa only [avg, eval_mul, eval_C, eval_pow, eval_X, mul_sum, mul_left_comm] using
      congrArg (fun z => c*z) h
  · intro f g _ _ hf hg
    simp only [avg, eval_add, mul_add, sum_add_distrib] at *
    rw [hf, hg]

theorem affine_poly (hm : Matches μ ν d) (a b : ℝ) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    avg μ.rule (fun t => p.eval ↑(a*t+b)) = avg ν (fun t => p.eval ↑(a*t+b)) := by
  let u : ℂ[X] := C (a:ℂ)*X + C (b:ℂ)
  have hu : u.natDegree ≤ 1 := by
    exact natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  have hh : (p.comp u).natDegree ≤ d := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hp hu).trans (Nat.mul_one _).le
  simpa [eval_comp, u] using avg_poly hm _ hh

def poly (x : Fin n → ℝ) (r : ℕ) : ℂ[X] :=
  X^r * ∏ i ∈ far x, ((X - C (x i : ℂ)) * C ((↑(√(1+x i^2)) : ℂ)⁻¹))

theorem eval_poly (x : Fin n → ℝ) (r : ℕ) (t : ℝ) :
    (poly x r).eval (t:ℂ) = (P x r t : ℂ) := by
  simp [poly, P, eval_prod, div_eq_mul_inv]

theorem degree_poly (x : Fin n → ℝ) (r : ℕ) :
    (poly x r).natDegree = r + (far x).card := by
  have h (i : Fin n) : (↑(√(1+x i^2)) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  unfold poly
  rw [natDegree_mul (by simp) (prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (X_sub_C_ne_zero _) (C_ne_zero.mpr (h i))), natDegree_X_pow, natDegree_prod]
  · simp [natDegree_mul_C, h]
  · intro i _
    exact mul_ne_zero (X_sub_C_ne_zero _) (C_ne_zero.mpr (h i))

def den (s t : ℝ) : ℂ := 1 - I * s * t
def pole (s : ℝ) : ℂ := -I / s

theorem den_norm (s t : ℝ) : 1 ≤ ‖den s t‖ := by
  have h : ‖den s t‖^2 = 1 + (s*t)^2 := by
    simp [den, Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg (den s t), sq_nonneg (s*t)]

theorem den_ne (s t : ℝ) : den s t ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le one_pos (den_norm s t))

theorem cancel (hm : Matches μ ν d) (a b : ℝ) {s : ℝ} (hs : 0 < s)
    (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    p.eval (pole s) * (avg μ.rule (fun t => (den s (a*t+b))⁻¹) -
      avg ν (fun t => (den s (a*t+b))⁻¹)) =
    avg μ.rule (fun t => p.eval ↑(a*t+b) / den s (a*t+b)) -
      avg ν (fun t => p.eval ↑(a*t+b) / den s (a*t+b)) := by
  let w := pole s
  let f := p - C (p.eval w)
  let g := f /ₘ (X - C w)
  have hg : g.natDegree ≤ d := by
    rw [show g = f /ₘ (X - C w) from rfl, natDegree_divByMonic f (monic_X_sub_C w)]
    exact (Nat.sub_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hp (by simp)))
  have he : (X - C w) * g = f := mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot, f])
  have h (t : ℝ) : p.eval (t:ℂ) / den s t =
      p.eval w * (den s t)⁻¹ - (I * s)⁻¹ * g.eval (t:ℂ) := by
    have e := congrArg (eval (t:ℂ)) he
    simp only [eval_mul, eval_sub, eval_X, eval_C, f] at e
    have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hw : I * s * w = 1 := by
      unfold w pole
      field_simp
      simp
    apply (div_eq_iff (den_ne s t)).mpr
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ (den_ne s t), mul_one]
    have hh : den s t = I * s * (w-t) := by rw [mul_sub, hw]; rfl
    rw [hh]
    have hh' : (I * s)⁻¹ * g.eval (t:ℂ) * (I * s * (w-t)) = (w-t)*g.eval (t:ℂ) := by
      field_simp
    rw [hh']
    linear_combination -e
  have ha (ρ : Rule κ n) : avg ρ (fun t => p.eval ↑(a*t+b) / den s (a*t+b)) =
      p.eval w * avg ρ (fun t => (den s (a*t+b))⁻¹) -
      (I*s)⁻¹ * avg ρ (fun t => g.eval ↑(a*t+b)) := by
    simp only [avg, h, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]
  rw [ha, ha, affine_poly hm a b g hg, sub_sub_sub_cancel_right, mul_sub]

theorem pole_bound {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x : Fin n → ℝ) (r : ℕ) :
    (s⁻¹)^r ≤ ‖(poly x r).eval (pole s)‖ := by
  simp only [poly, eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_C, norm_mul,
    norm_pow, norm_prod]
  have hw : ‖pole s‖ = s⁻¹ := by simp [pole, abs_of_pos hs]
  rw [hw]
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_prod₀
  intro i _
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    ← div_eq_mul_inv]
  apply (one_le_div (by positivity)).mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _, ?_⟩
  have hi := one_le_inv₀ hs |>.mpr hs1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pole, div_eq_mul_inv]
  rw [show s * (s⁻¹ * s⁻¹) = s⁻¹ by field_simp]
  nlinarith

def scaledMass (ρ : Rule κ n) (a b : ℝ) (x : Fin n → ℝ) (r : ℕ) :=
  ρ.sum fun t => P x r (a*t+b) ^ 2

theorem mass_match (hm : Matches μ ν d) (a b : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, x i = a*μ.node i+b) {r : ℕ} (hr : 2*(r+(far x).card) ≤ d) :
    scaledMass ν a b x r = mass x r := by
  have h := affine_poly hm a b (poly x r ^ 2)
    (natDegree_pow_le.trans (by rw [degree_poly]; exact hr))
  apply Complex.ofReal_injective
  simp only [avg, eval_pow, eval_poly, Input.rule, Complex.ofReal_one, one_mul,
    mass, scaledMass, Rule.sum, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    ← hx] at h ⊢
  exact h.symm

theorem avg_bound (ρ : Rule κ n) (a b s : ℝ) (x : Fin n → ℝ) (r : ℕ) :
    ‖avg ρ (fun t => (poly x r ^ 2).eval ↑(a*t+b) / den s (a*t+b))‖ ≤
      scaledMass ρ a b x r := by
  unfold avg scaledMass Rule.sum
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  dsimp only
  rw [norm_mul, eval_pow, eval_poly, norm_div, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (ρ.positive i), sq_abs]
  exact mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) (den_norm _ _)) (ρ.positive i).le

def resolvent (ρ : Rule κ n) (a b s : ℝ) :=
  avg ρ (fun t => (den s (a*t+b))⁻¹)

theorem resolvent_bound (hm : Matches μ ν d) (a b : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, x i = a*μ.node i+b) {r : ℕ} (hr : 2*(r+(far x).card) ≤ d)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ‖resolvent μ.rule a b s - resolvent ν a b s‖ ≤ 2 * mass x r * s^(2*r) := by
  have h := cancel hm a b hs (poly x r ^ 2)
    (natDegree_pow_le.trans (by rw [degree_poly]; exact hr))
  have e := (norm_sub_le _ _).trans (add_le_add (avg_bound μ.rule a b s x r)
    (avg_bound ν a b s x r))
  have hμ : scaledMass μ.rule a b x r = mass x r := by
    simp [scaledMass, Rule.sum, Input.rule, mass, ← hx]
    rfl
  rw [← h, norm_mul, eval_pow, norm_pow, hμ, mass_match hm a b hx hr, ← two_mul] at e
  have hh := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pole_bound hs hs1 x r) 2) (norm_nonneg _)).trans e
  rw [← pow_mul, mul_comm r, inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm (s^_)] at hh
  exact hh

def logPhi (ρ : Rule κ n) (a b s : ℝ) :=
  (-1/2 : ℂ) * avg ρ (fun t => Complex.log (den s (a*t+b)))

def slope (ρ : Rule κ n) (a b s : ℝ) :=
  (-1/2 : ℂ) * avg ρ (fun t => (-I * ↑(a*t+b)) / den s (a*t+b))

theorem hasSlope (ρ : Rule κ n) (a b s : ℝ) :
    HasDerivAt (logPhi ρ a b) (slope ρ a b s) s := by
  unfold logPhi slope avg
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  let t := a*ρ.node i+b
  have h : HasDerivAt (fun u => den u t) (-I * t) s := by
    simpa [den] using (((show HasDerivAt (fun u : ℝ => (u:ℂ)) 1 s from by simpa using! (Complex.ofRealCLM.hasDerivAt (x := s))).const_mul I).mul_const (t:ℂ)).const_sub 1
  exact h.clog_real (Or.inl (by simp [den]))

theorem slope_eq (ρ : Rule κ n) (a b s : ℝ) :
    s * slope ρ a b s = (resolvent ρ a b s - n) / 2 := by
  have h (t : ℝ) : (s:ℂ) * ((-I * t) / den s t) = 1 - (den s t)⁻¹ := by
    rw [← mul_div_assoc, eq_sub_iff_add_eq, ← one_div, ← add_div, div_eq_iff (den_ne _ _)]
    unfold den
    ring
  have ht : (∑ i, (ρ.mass i : ℂ)) = n := by exact_mod_cast ρ.total
  unfold slope resolvent avg
  rw [mul_left_comm, mul_sum]
  simp_rw [mul_left_comm (s:ℂ) (↑(ρ.mass _):ℂ), h, mul_sub, mul_one, sum_sub_distrib, ht]
  ring

theorem delta_bound (hm : Matches μ ν d) (a b : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, x i = a*μ.node i+b) {r : ℕ} (hr : 2*(r+(far x).card) ≤ d)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s * ‖slope μ.rule a b s - slope ν a b s‖ ≤ mass x r * s^(2*r) := by
  have hh : (s:ℂ) * (slope μ.rule a b s - slope ν a b s) =
      (resolvent μ.rule a b s - resolvent ν a b s) / 2 := by
    rw [mul_sub, slope_eq, slope_eq]
    ring
  have e := congrArg norm hh
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_div,
    Complex.norm_ofNat] at e
  rw [e]
  linarith [resolvent_bound hm a b hx hr hs hs1]

theorem logPhi_nonpos (ρ : Rule κ n) (a b s : ℝ) : (logPhi ρ a b s).re ≤ 0 := by
  have h : 0 ≤ (avg ρ (fun t => Complex.log (den s (a*t+b)))).re := by
    rw [avg, Complex.re_sum]
    apply sum_nonneg
    intro i _
    simp only [Complex.re_ofReal_mul, Complex.log_re]
    exact mul_nonneg (ρ.positive i).le (Real.log_nonneg (den_norm _ _))
  unfold logPhi
  rw [neg_div, neg_mul, Complex.neg_re, neg_nonpos]
  simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) h

theorem integral_bound (hm : Matches μ ν d) (a b : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, x i = a*μ.node i+b) {r : ℕ} (hr : 2*(r+(far x).card) ≤ d) (hr0 : 0 < r) :
    (∫ s in (0 : ℝ)..1, ‖Complex.exp (logPhi μ.rule a b s) -
      Complex.exp (logPhi ν a b s)‖ / s) ≤ mass x r / (4 * (r : ℝ)^2) := by
  have hc (ρ : Rule κ n) : Continuous (logPhi ρ a b) :=
    continuous_iff_continuousAt.mpr fun s => (hasSlope ρ a b s).continuousAt
  refine lowFrequencyIntegral hr0 (sum_nonneg fun i _ => sq_nonneg _)
    ?_ (hc _).continuousOn (hc _).continuousOn
    (fun s _ => ⟨logPhi_nonpos _ _ _ _, logPhi_nonpos _ _ _ _⟩) ?_
  · simp [logPhi, avg, den]
  exact fun s hs => ⟨_, (hasSlope _ _ _ _).sub (hasSlope _ _ _ _),
    delta_bound hm a b hx hr hs.1 hs.2.le⟩

theorem split_threshold (hq : 16 ≤ q) (z : ℝ) (hμ : ∃ i j, μ.node i ≠ μ.node j) :
    ∃! T : ℝ, 0 < T ∧ energy (fun i => 2*T*(μ.node i-z)) = q * log (5/4) / 2 := by
  have hu : ∃ i, 2*(μ.node i-z) ≠ 0 := by
    by_contra! h
    obtain ⟨i,j,hij⟩ := hμ
    exact hij (by linarith [h i, h j])
  have ha : 0 < (q:ℝ) * log (5/4) / 2 :=
    div_pos (mul_pos (by exact_mod_cast (show 0 < q by omega)) (log_pos (by norm_num))) (by norm_num)
  simpa only [show ∀ (t y : ℝ), t*(2*y) = 2*t*y from fun t y => by ring] using split hu ha

theorem low (hq : 16 ≤ q) (hm : Matches μ ν (2*q-2)) (a b : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, x i = a*μ.node i+b) (he : energy x = q * log (5/4) / 2) :
    let r := order q x
    q - 1 ≤ 2*r ∧ 0 < r ∧
    mass x r ≤ 20 * energy x * (5/16:ℝ)^((q:ℝ)/2) ∧
    (∀ s ∈ Ioc (0:ℝ) 1, s * ‖slope μ.rule a b s - slope ν a b s‖ ≤ mass x r * s^(2*r)) ∧
    (∫ s in (0 : ℝ)..1, ‖Complex.exp (logPhi μ.rule a b s) -
      Complex.exp (logPhi ν a b s)‖ / s) ≤ mass x r / (4 * (r : ℝ)^2) := by
  have hf := far_lt hq he
  dsimp only [order]
  exact ⟨by omega, by omega, mass_bound (q := q) (by omega) (by omega) hf,
    fun _ hs => delta_bound hm a b hx (by omega) hs.1 hs.2,
    integral_bound hm a b hx (by omega) (by omega)⟩

end Moment
end Spectral
