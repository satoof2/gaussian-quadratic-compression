module

public import Spectral.LowerLaplace
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public noncomputable section
namespace Spectral

def lowerH (κ : ℝ) := κ / (1 + κ) - 1 / 2
def lowerB (κ : ℝ) := 1 + 3 * κ / 2
def lowerError (κ : ℝ) (k : ℕ) :=
  (lowerH κ / (8 * Real.exp 1)) ^ (2 * k) /
    (24 * k * lowerB κ ^ (((k : ℝ) + 1) / 2))

variable {κ : ℝ} {k : ℕ}

theorem lowerH_pos (hκ : 1 < κ) : 0 < lowerH κ := by
  unfold lowerH
  rw [sub_pos, lt_div_iff₀ (by linarith : 0 < 1 + κ)]
  linarith

def lowerGrid (κ : ℝ) (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  1 / 2 + i.val * (lowerH κ / k)

theorem lowerGrid_bounds (hκ : 1 < κ) (hk : 0 < k) (i : Fin (k + 1)) :
    lowerGrid κ k i ∈ Set.Icc (1/2) (κ / (1+κ)) := by
  have hp := lowerH_pos hκ
  have hi : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold lowerGrid
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  calc
    _ ≤ 1/2 + k * (lowerH κ / k) := by gcongr
    _ = _ := by rw [mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]; unfold lowerH; ring

def lowerInput (hκ : 1 < κ) (hk : 0 < k) : Input κ (k+1) where
  positive := Nat.succ_pos _
  node i := lowerGrid κ k i / (1 - lowerGrid κ k i)
  bounds i := by
    obtain ⟨ha,hb⟩ := lowerGrid_bounds hκ hk i
    have hp : 0 < 1 + κ := by linarith
    have hc := (le_div_iff₀ hp).mp hb
    have hd : 0 < 1 - lowerGrid κ k i := by
      have : κ / (1+κ) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
      linarith
    exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

def lowerTransform (x : ℝ) := x / (1+x)

theorem lowerInput_transform (hκ : 1 < κ) (hk : 0 < k) (i : Fin (k+1)) :
    lowerTransform ((lowerInput hκ hk).node i) = lowerGrid κ k i := by
  have hu := (lowerGrid_bounds hκ hk i).2
  have : κ / (1+κ) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hd : 1 - lowerGrid κ k i ≠ 0 := by linarith
  simp only [lowerTransform, lowerInput]
  have he : 1 + lowerGrid κ k i / (1 - lowerGrid κ k i) =
      1 / (1 - lowerGrid κ k i) := by field_simp; ring
  rw [he, div_div_div_cancel_right₀ hd, div_one]

theorem lower_large (hκ : 1 < κ) (hk : 0 < k) {d : ℝ}
    (h : 1 / 2 ≤ 3 * d * lowerB κ ^ (((k : ℝ) + 1) / 2)) :
    lowerError κ k ≤ d := by
  have hb : 0 < lowerB κ := by unfold lowerB; linarith
  have hp := lowerH_pos hκ
  have hu : κ / (1+κ) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hx : lowerH κ / (8 * Real.exp 1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by unfold lowerH; linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold lowerError
  apply (div_le_iff₀ (by positivity)).mpr
  refine (pow_le_one₀ (by positivity) hx).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * (k : ℝ) by positivity)]

open Polynomial Finset

private theorem grid_peak (hκ : 1 < κ) (hk : 0 < k) (a : Fin k → ℝ) :
    ∃ i : Fin (k+1), (lowerH κ / (2 * Real.exp 1)) ^ k ≤
      |∏ j, (lowerGrid κ k i - a j)| := by
  let t := lowerH κ / k
  have ht : 0 < t := div_pos (lowerH_pos hκ) (by positivity)
  let b := fun j => (a j - 1/2) / t
  let P : ℝ[X] := ∏ j, (X - C (b j))
  have hm : P.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hn : P.natDegree = k := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp
  have hf := congrFun P.fwdDiff_iter_degree_eq_factorial (0 : ℝ)
  rw [hn, hm.leadingCoeff, one_smul, fwdDiff_iter_eq_sum_shift] at hf
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.natCast_apply] at hf
  obtain ⟨i,hi⟩ : ∃ i : Fin (k+1), (k.factorial : ℝ) / 2^k ≤ |P.eval (i.val : ℝ)| := by
    by_contra! h
    have hs : ∑ i ∈ range (k+1), |((-1 : ℤ) ^ (k-i) * k.choose i) • P.eval (i : ℝ)| <
        ∑ i ∈ range (k+1), (k.choose i : ℝ) * ((k.factorial : ℝ) / 2^k) := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
      intro i hi
      have hil := mem_range.mp hi
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, one_mul]
      exact mul_lt_mul_of_pos_left (h ⟨i,hil⟩) (by exact_mod_cast Nat.choose_pos (by omega : i ≤ k))
    rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] at hs
    have hc := (abs_sum_le_sum_abs _ _).trans_lt hs
    rw [hf, Nat.abs_cast] at hc
    exact lt_irrefl _ hc
  refine ⟨i, ?_⟩
  have he : ∏ j, (lowerGrid κ k i - a j) = t^k * P.eval (i.val : ℝ) := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    rw [show t^k = ∏ _j : Fin k, t by simp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    change 1/2 + i.val * t - a j = t * (i.val - (a j - 1/2) / t)
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < t^k)]
  have hfac : ((k : ℝ) / Real.exp 1)^k ≤ k.factorial := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hs : 1 ≤ Real.sqrt (2 * Real.pi * k) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [Real.two_le_pi])
    exact (le_mul_of_one_le_left (by positivity) hs).trans (Stirling.le_factorial_stirling k)
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (pow_nonneg ht.le k))
  calc
    _ = t^k * (((k : ℝ) / Real.exp 1)^k / 2^k) := by
      rw [← div_pow, ← mul_pow]
      congr 1
      unfold t
      field_simp
    _ ≤ _ := by gcongr


def lowerGap {n : ℕ} (ρ ν : Rule κ n) (f : ℝ → ℝ) :=
  ρ.sum (f ∘ lowerTransform) - ν.sum (f ∘ lowerTransform)

private theorem product_gap {n : ℕ} (ρ ν : Rule κ n) (a : Fin k → ℝ)
    (ha : ∀ i, |a i| ≤ 1) {M : ℝ}
    (hm : ∀ j : ℕ, j ≤ 2*k → |lowerGap ρ ν (· ^ j)| ≤ M)
    (s : Finset (Fin k)) (j : ℕ) (hj : j + 2*s.card ≤ 2*k) :
    |lowerGap ρ ν (fun x => x^j * (∏ i ∈ s, (x - a i))^2)| ≤ 4^s.card * M := by
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using hm j (by simpa using hj)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hj ⊢
    let f := fun (l : ℕ) (x : ℝ) => x^l * (∏ r ∈ s, (x - a r))^2
    have he (σ : Rule κ n) :
        σ.sum ((fun x => x^j * (∏ r ∈ insert i s, (x - a r))^2) ∘ lowerTransform) =
        σ.sum (f (j+2) ∘ lowerTransform) - 2*a i * σ.sum (f (j+1) ∘ lowerTransform) +
          a i ^ 2 * σ.sum (f j ∘ lowerTransform) := by
      simp only [Rule.sum, Function.comp_apply, f, prod_insert hi, mul_sum,
        ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      ring
    have eq : lowerGap ρ ν (fun x => x^j * (∏ r ∈ insert i s, (x - a r))^2) =
        lowerGap ρ ν (f (j+2)) - 2*a i * lowerGap ρ ν (f (j+1)) +
          a i ^ 2 * lowerGap ρ ν (f j) := by
      unfold lowerGap
      rw [he ρ, he ν]
      ring
    rw [eq, pow_succ (4:ℝ)]
    have hb (l : ℕ) (hl : l ≤ j+2) : |lowerGap ρ ν (f l)| ≤ 4^s.card * M :=
      ih l (by omega)
    have h1 := mul_le_mul (ha i) (hb (j+1) (by omega)) (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul (pow_le_one₀ (abs_nonneg _) (ha i) (n := 2))
      (hb j (by omega)) (abs_nonneg _) zero_le_one
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [hb (j+2) le_rfl]

theorem lower_of_moments (hκ : 1 < κ) (hk : 0 < k) (ν : Rule κ (k+1))
    (hν : ν.size ≤ k) {d : ℝ}
    (hm : ∀ j : ℕ, j ≤ 2*k →
      |lowerGap (lowerInput hκ hk).rule ν (· ^ j)| ≤
        24 * k * 4^k * d * lowerB κ ^ (((k : ℝ) + 1) / 2)) :
    lowerError κ k ≤ d := by
  have hn : 0 < ν.size := by
    by_contra! h
    have : IsEmpty (Fin ν.size) := ⟨fun i => (Nat.not_lt_of_ge (h.trans (Nat.zero_le _))) i.isLt⟩
    have ht := ν.total
    simp only [sum_of_isEmpty, Nat.cast_add, Nat.cast_one] at ht
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let idx : Fin k → Fin ν.size := fun i =>
    if h : i.val < ν.size then ⟨i.val,h⟩ else ⟨0,hn⟩
  let a := fun i => lowerTransform (ν.node (idx i))
  have ha (i) : |a i| ≤ 1 := by
    have hp := (ν.bounds (idx i)).1
    unfold a lowerTransform
    rw [abs_of_pos (div_pos (by linarith) (by linarith))]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hz : ν.sum ((fun x => (∏ j, (x - a j))^2) ∘ lowerTransform) = 0 := by
    apply sum_eq_zero
    intro i _
    have hi : idx (Fin.castLE hν i) = i := by simp [idx, i.isLt]
    have he : ∏ j, (lowerTransform (ν.node i) - a j) = 0 :=
      prod_eq_zero (mem_univ (Fin.castLE hν i)) (by simp [a, hi])
    simp [he]
  have hu := product_gap _ _ a ha hm univ 0 (by simp)
  simp only [pow_zero, one_mul, card_univ, Fintype.card_fin, lowerGap, hz, sub_zero] at hu
  obtain ⟨i,hi⟩ := grid_peak hκ hk a
  have hs := pow_le_pow_left₀ (by have := lowerH_pos hκ; positivity) hi 2
  rw [sq_abs] at hs
  have hb : 0 < lowerB κ := by unfold lowerB; linarith
  unfold lowerError
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^k * 4^k)
  calc
    _ = ((lowerH κ / (2 * Real.exp 1))^k)^2 := by
      rw [mul_comm 2 k, pow_mul, ← sq, ← mul_pow, ← mul_pow]
      ring_nf
    _ ≤ _ := hs
    _ ≤ |(lowerInput hκ hk).rule.sum ((fun x => (∏ j, (x - a j))^2) ∘ lowerTransform)| := by
      apply le_trans _ (le_abs_self _)
      simp only [Rule.sum, Input.rule, Function.comp_apply, lowerInput_transform, one_mul]
      exact single_le_sum (f := fun l => (∏ j, (lowerGrid κ k l - a j))^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ _ := hu.trans (by exact le_of_eq (by ring))

open Complex Filter Topology Metric
variable {n : ℕ}

private theorem in_slit {s : ℂ} (hs : 0 < s.re) {b : ℝ} (hb : 1 ≤ b) :
    1 + s * (b : ℂ) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  simp
  nlinarith

private def logD (ρ : Rule κ n) : ℕ → ℂ → ℂ
  | 0 => lowerLog ρ
  | j+1 => fun s => ∑ i, (-(ρ.mass i : ℂ) / 2) *
      ((-1 : ℂ)^j * j.factorial * ((ρ.node i : ℂ) / (1+s*ρ.node i))^(j+1))

private theorem logD_deriv (ρ : Rule κ n) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (logD ρ j) (logD ρ (j+1) s) s := by
  cases j with
  | zero =>
    simp only [logD]
    apply HasDerivAt.fun_sum
    intro i _
    have he := (((hasDerivAt_id' s).mul_const (ρ.node i : ℂ)).const_add 1).clog
      (in_slit hs (ρ.bounds i).1)
    simpa using he.const_mul (-(ρ.mass i : ℂ) / 2)
  | succ j =>
    simp only [logD]
    apply HasDerivAt.fun_sum
    intro i _
    have hn := slitPlane_ne_zero (in_slit hs (ρ.bounds i).1)
    have hd : HasDerivAt (fun z : ℂ => (ρ.node i : ℂ) / (1+z*ρ.node i))
        (-((ρ.node i : ℂ) / (1+s*ρ.node i))^2) s := by
      convert (hasDerivAt_const s (ρ.node i : ℂ)).div
        (((hasDerivAt_id' s).mul_const (ρ.node i : ℂ)).const_add 1) hn using 1
      simp [sq, neg_div, div_mul_div_comm]
    convert ((hd.pow (j+1)).const_mul ((-1 : ℂ)^j * j.factorial)).const_mul
      (-(ρ.mass i : ℂ) / 2) using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, pow_succ]
    ring

private theorem gap_deriv (ρ ν : Rule κ n) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv j (fun z => lowerLog ρ z - lowerLog ν z) s = logD ρ j s - logD ν j s := by
  induction j generalizing s with
  | zero => simp [logD]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (fun z => lowerLog ρ z - lowerLog ν z) =ᶠ[𝓝 s]
        fun z => logD ρ j z - logD ν j z :=
      (continuous_re.continuousAt.eventually (lt_mem_nhds hs)).mono fun z hz => ih hz
    rw [he.deriv_eq]
    exact ((logD_deriv ρ j hs).sub (logD_deriv ν j hs)).deriv

private theorem disk_pos {s : ℂ} (hs : ‖s - 1‖ ≤ 1/2) : 0 < s.re := by
  have h := (abs_le.mp ((abs_re_le_norm _).trans hs)).1
  simp only [sub_re, one_re] at h
  linarith

private theorem logD_one (ρ : Rule κ n) (j : ℕ) :
    logD ρ (j+1) 1 = ((-1 : ℂ)^j * j.factorial * (-1/2)) *
      (ρ.sum ((· ^ (j+1)) ∘ lowerTransform) : ℂ) := by
  simp only [logD, Rule.sum, Function.comp_apply, lowerTransform, ofReal_sum,
    ofReal_mul, ofReal_pow, ofReal_div, ofReal_add, ofReal_one, one_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem log_real (ρ : Rule κ n) : (lowerLog ρ 1).im = 0 := by
  unfold lowerLog
  rw [im_sum]
  apply sum_eq_zero
  intro i _
  have hp : 0 ≤ 1 + ρ.node i := by linarith [(ρ.bounds i).1]
  rw [one_mul, ← ofReal_one, ← ofReal_add, ← ofReal_log hp]
  simp

private theorem laplace_inv_bound (ρ : Rule κ n) (hκ : 1 < κ)
    {s : ℂ} (hs : ‖s - 1‖ ≤ 1/2) :
    ‖(exp (lowerLog ρ s))⁻¹‖ ≤ lowerB κ ^ ((n : ℝ) / 2) := by
  have hb : 0 < lowerB κ := by unfold lowerB; linarith
  rw [← exp_neg, norm_exp, Real.rpow_def_of_pos hb, Real.exp_le_exp, neg_re,
    lowerLog, re_sum, ← sum_neg_distrib, ← ρ.total, sum_div, mul_sum]
  apply sum_le_sum
  intro i _
  have hn := slitPlane_ne_zero (in_slit (disk_pos hs) (ρ.bounds i).1)
  have hnorm : ‖1 + s * (ρ.node i : ℂ)‖ ≤ lowerB κ := by
    have hz : ‖s‖ ≤ 3/2 := by
      have := norm_sub_norm_le s 1
      rw [norm_one] at this
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos
      (show 0 < ρ.node i by linarith [(ρ.bounds i).1])]
    unfold lowerB
    nlinarith [(ρ.bounds i).1, (ρ.bounds i).2]
  have hl := Real.log_le_log (norm_pos_iff.mpr hn) hnorm
  simp [mul_re, log_re]
  nlinarith [ρ.positive i]

private theorem cauchy_gap (ρ ν : Rule κ n) {D : ℝ}
    (hD : D ≤ 1/2)
    (hb : ∀ s : ℂ, ‖s - 1‖ ≤ 1/2 → ‖exp (lowerLog ρ s - lowerLog ν s) - 1‖ ≤ D)
    (j : ℕ) :
    ‖logD ρ j 1 - logD ν j 1‖ ≤ j.factorial * (2 * D) / (1/2)^j := by
  let g := fun z => lowerLog ρ z - lowerLog ν z
  have hg (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ g z :=
    (logD_deriv ρ 0 hz).differentiableAt.sub (logD_deriv ν 0 hz).differentiableAt
  have he : (fun z => log (exp (g z))) =ᶠ[𝓝 1] g := by
    have hc : ContinuousAt (fun z => (g z).im) 1 := continuous_im.continuousAt.comp (hg 1 (by simp)).continuousAt
    have h0 : (g 1).im = 0 := by simp [g, log_real]
    have hmem : (g 1).im ∈ Set.Ioo (-Real.pi) Real.pi := by
      rw [h0]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
    filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hmem)] with z hz
    exact log_exp hz.1 hz.2.le
  rw [← gap_deriv ρ ν j (s := 1) (by simp), ← he.iteratedDeriv_eq j]
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num)
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' := mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hz)
    exact (((hg z (disk_pos hz')).cexp).clog (mem_slitPlane_iff.mpr
      (Or.inl (disk_pos ((hb z hz').trans hD))))).differentiableWithinAt
  · intro z hz
    have h : ‖exp (g z) - 1‖ ≤ D := hb z (mem_sphere_iff_norm.mp hz).le
    have h' := norm_log_one_add_half_le_self (h.trans hD)
    rw [add_sub_cancel] at h'
    linarith [norm_nonneg (exp (g z) - 1)]

private theorem moment_gap (ρ ν : Rule κ n) {D : ℝ}
    (hD : D ≤ 1/2)
    (hb : ∀ s : ℂ, ‖s - 1‖ ≤ 1/2 → ‖exp (lowerLog ρ s - lowerLog ν s) - 1‖ ≤ D)
    (j : ℕ) :
    |lowerGap ρ ν (· ^ j)| ≤ 4 * j * 2^j * D := by
  cases j with
  | zero => simp [lowerGap, Rule.sum, ρ.total, ν.total]
  | succ j =>
    have h := cauchy_gap ρ ν hD hb (j+1)
    rw [logD_one, logD_one, ← mul_sub, ← ofReal_sub, norm_mul, norm_real,
      Real.norm_eq_abs, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_natCast, norm_div, norm_neg, norm_one,
      Complex.norm_ofNat, Nat.factorial_succ, Nat.cast_mul] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j.factorial : ℝ) * (1/2))
    apply h.trans
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    exact le_of_eq (by ring)

private theorem ratio_bound (ρ ν : Rule κ n) (hκ : 1 < κ)
    (s : ℂ) (hs : ‖s - 1‖ ≤ 1/2) :
    ‖exp (lowerLog ρ s - lowerLog ν s) - 1‖ ≤
      3 * dK ρ ν (fun _ q => q) * lowerB κ ^ ((n : ℝ) / 2) := by
  rw [exp_sub, div_sub_one (exp_ne_zero _), div_eq_mul_inv, norm_mul]
  have h := lowerLaplace_gap ρ ν s hs
  rw [lowerLaplace_eq ρ s hs, lowerLaplace_eq ν s hs] at h
  exact mul_le_mul h (laplace_inv_bound ν hκ hs) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem worst_lower_bound {κ : ℝ} {k : ℕ} (hκ : 1 < κ) (hk : 0 < k) :
    ∃ μ : Input κ (k + 1), ∀ ν : Rule κ (k + 1), Admissible μ ν k →
      lowerError κ k ≤ dK μ.rule ν (fun _ q => q) := by
  let μ := lowerInput hκ hk
  refine ⟨μ, fun ν hν => ?_⟩
  let d := dK μ.rule ν (fun _ q => q)
  let D := 3 * d * lowerB κ ^ (((k : ℝ) + 1) / 2)
  have hb (s : ℂ) (hs : ‖s - 1‖ ≤ 1/2) :
      ‖exp (lowerLog μ.rule s - lowerLog ν s) - 1‖ ≤ D := by
    simpa [D, d] using ratio_bound μ.rule ν hκ s hs
  by_cases hD : 1/2 ≤ D
  · exact lower_large hκ hk hD
  have hp : 0 ≤ D := (norm_nonneg _).trans (hb 1 (by norm_num))
  apply lower_of_moments hκ hk ν hν
  intro j hj
  refine (moment_gap μ.rule ν (le_of_not_ge hD) hb j).trans ?_
  calc
    _ ≤ 4 * ((2*k : ℕ) : ℝ) * 2^(2*k) * D := by gcongr; norm_num
    _ = _ := by
      unfold D d μ
      rw [pow_mul]
      push_cast
      ring

end Spectral
