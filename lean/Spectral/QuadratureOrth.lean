module
public import Spectral.Distances
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public noncomputable section
namespace Spectral
namespace Orth
open Polynomial Finset
variable {κ : ℝ} {n k : ℕ} (μ : Input κ n)

def supp := univ.image μ.node

theorem mem_supp (i : Fin n) : μ.node i ∈ supp μ := mem_image_of_mem _ (mem_univ i)

theorem pack (s : Finset ℝ) (hs : s.card ≤ k) (w : ℝ → ℝ)
    (hb : ∀ x ∈ s, x ∈ Set.Icc 1 κ) (hp : ∀ x ∈ s, 0 < w x)
    (ht : ∑ x ∈ s, w x = (n:ℝ)) :
    ∃ ν : Rule κ n, Admissible μ ν k ∧ ∀ f, ν.sum f = ∑ x ∈ s, w x * f x := by
  let e := s.equivFin.symm
  have he (f : ℝ → ℝ) : ∑ i, f (e i) = ∑ x ∈ s, f x :=
    (Fintype.sum_equiv e _ (fun x => f x) (fun _ => rfl)).trans (sum_attach s f)
  exact ⟨⟨s.card, fun i => e i, fun i => w (e i), fun i => hb _ (e i).property,
    fun i => hp _ (e i).property, (he w).trans ht⟩, hs, fun f => he (fun x => w x * f x)⟩

theorem merge (hs : (supp μ).card ≤ k) :
    ∃ ν : Rule κ n, Admissible μ ν k ∧ ∀ d, Matches μ ν d := by
  let w := fun x => ((univ.filter fun i => μ.node i = x).card : ℝ)
  have he (f : ℝ → ℝ) : ∑ x ∈ supp μ, w x * f x = ∑ i, f (μ.node i) := by
    rw [← sum_fiberwise_of_maps_to (t := supp μ) (g := μ.node)
      (fun i _ => mem_supp μ i) (fun i => f (μ.node i))]
    apply sum_congr rfl
    intro x _
    rw [show w x * f x = ∑ _i ∈ univ.filter (fun i => μ.node i = x), f x by simp [w]]
    exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2.symm
  have hb : ∀ x ∈ supp μ, x ∈ Set.Icc 1 κ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact μ.bounds i
  have hp : ∀ x ∈ supp μ, 0 < w x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  obtain ⟨ν,hν,h⟩ := pack μ _ hs w hb hp (by simpa using he (fun _ => 1))
  refine ⟨ν,hν,fun d j _ => ?_⟩
  rw [Rule.moment, Rule.moment, h, he]
  simp [Rule.sum, Input.rule]
  rfl

theorem witness {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree < (supp μ).card) :
    ∃ i, p.eval (μ.node i) ≠ 0 := by
  by_contra! h
  apply hp
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (supp μ)
  · rw [degree_eq_natDegree hp]; exact_mod_cast hd
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact h i

abbrev V (k : ℕ) := degreeLT ℝ k

def pairing (p : ℝ[X]) : Module.Dual ℝ (V k) where
  toFun q := ∑ i, p.eval (μ.node i) * (q.val.eval (μ.node i))
  map_add' := by intros; simp [mul_add, sum_add_distrib]
  map_smul' := by intros; simp [eval_smul, mul_sum, mul_left_comm]

def gram : V k →ₗ[ℝ] Module.Dual ℝ (V k) where
  toFun p := pairing μ p.val
  map_add' := by intros; ext; simp [pairing, add_mul, sum_add_distrib]
  map_smul' := by intros; ext; simp [pairing, eval_smul, mul_sum, mul_assoc]


theorem sq_pos {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree < (supp μ).card) :
    0 < ∑ i, (p.eval (μ.node i))^2 := by
  obtain ⟨i,hi⟩ := witness μ hp hd
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

theorem gram_pos (hs : k < (supp μ).card) (p : V k) (hp : p ≠ 0) :
    0 < gram μ p p := by
  have hn : p.val ≠ 0 := fun h => hp (Subtype.ext h)
  have hd := mem_degreeLT.mp p.property
  rw [degree_eq_natDegree hn] at hd
  have hl : p.val.natDegree < k := by exact_mod_cast hd
  simpa [gram, pairing, sq] using sq_pos μ hn (hl.trans hs)

def IsOrth (p : ℝ[X]) (k : ℕ) :=
  ∀ q : ℝ[X], q.degree < k → ∑ i, p.eval (μ.node i) * q.eval (μ.node i) = 0

theorem orthogonal (hs : k < (supp μ).card) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = k ∧ IsOrth μ p k := by
  let _ : FiniteDimensional ℝ (V k) := Module.Finite.equiv (degreeLTEquiv ℝ k).symm
  have hi : Function.Injective (gram μ (k := k)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p h
    by_contra hn
    have he := gram_pos μ hs p hn
    rw [h] at he
    exact lt_irrefl _ he
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi
  obtain ⟨q,hq⟩ := sur (pairing μ (X^k))
  have hd := mem_degreeLT.mp q.property
  refine ⟨X^k - q.val, monic_X_pow_sub hd, ?_, ?_⟩
  · apply natDegree_eq_of_degree_eq_some
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]; exact hd
  intro t ht
  have he := DFunLike.congr_fun hq (⟨t,mem_degreeLT.mpr ht⟩ : V k)
  simp only [gram, pairing, LinearMap.coe_mk, AddHom.coe_mk] at he
  simp only [eval_sub, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.mpr he.symm


def Inside (x : ℝ) := ∃ i j, μ.node i < x ∧ x < μ.node j

def changes (s : Finset ℝ) : ℝ[X] := ∏ x ∈ s, (X - C x)

theorem sign_product (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ (s : Finset ℝ) (c : ℝ), (∀ x ∈ s, Inside μ x ∧ p.eval x = 0) ∧
      ∀ i, p.eval (μ.node i) ≠ 0 →
        0 < c * (p.eval (μ.node i) * (changes s).eval (μ.node i)) := by
  by_cases h : ∃ i j, p.eval (μ.node i) < 0 ∧ 0 < p.eval (μ.node j)
  · obtain ⟨i,j,hi,hj⟩ := h
    have hz : ∃ z, Inside μ z ∧ p.eval z = 0 := by
      rcases le_total (μ.node i) (μ.node j) with hle | hle
      · obtain ⟨z,hz,he⟩ := intermediate_value_Ioo hle p.continuous.continuousOn
          (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hi,hj⟩)
        exact ⟨z,⟨i,j,hz⟩,he⟩
      obtain ⟨z,hz,he⟩ := intermediate_value_Ioo' hle p.continuous.continuousOn
        (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hi,hj⟩)
      exact ⟨z,⟨j,i,hz⟩,he⟩
    obtain ⟨z,hz,he⟩ := hz
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot z from he)
    have hn : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp : (X-C z)*q ≠ 0)
    have hd : q.natDegree < p.natDegree := by
      rw [hq, natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_X_sub_C]; omega
    obtain ⟨s,c,hr,hc⟩ := sign_product q hn
    have hroot (x) (hx : x ∈ s) : Inside μ x ∧ p.eval x = 0 :=
      ⟨(hr x hx).1, by rw [hq, eval_mul, (hr x hx).2, mul_zero]⟩
    by_cases hmem : z ∈ s
    · refine ⟨s.erase z,c,fun x hx => hroot x (mem_of_mem_erase hx), ?_⟩
      intro l hl
      have hh := hc l (fun hh => hl (by rw [hq, eval_mul, hh, mul_zero]))
      have e : changes s = (X-C z)*changes (s.erase z) :=
        (mul_prod_erase s (fun x => X-C x) hmem).symm
      rw [e, eval_mul] at hh
      rw [hq, eval_mul]
      exact hh.trans_eq (by ring)
    refine ⟨insert z s,c,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨hz,he⟩
      exact hroot x hx
    intro l hl
    rw [hq, eval_mul] at hl ⊢
    have hh := hc l (right_ne_zero_of_mul hl)
    have e : changes (insert z s) = (X-C z)*changes s := prod_insert hmem
    rw [e,eval_mul]
    exact (mul_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul hl)) hh).trans_eq (by ring)
  by_cases hm : ∃ i, p.eval (μ.node i) < 0
  · obtain ⟨i,hi⟩ := hm
    refine ⟨∅,-1,by simp,fun j hj => ?_⟩
    have hj' := lt_of_le_of_ne (le_of_not_gt fun h' => h ⟨i,j,hi,h'⟩) hj
    simpa [changes] using hj'
  refine ⟨∅,1,by simp,fun i hi => ?_⟩
  have hi' := lt_of_le_of_ne (le_of_not_gt fun h' => hm ⟨i,h'⟩) hi.symm
  simpa [changes] using hi'
termination_by p.natDegree


theorem simple_roots (hs : k < (supp μ).card) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = k) (ho : IsOrth μ p k) :
    ∃ s : Finset ℝ, s.card = k ∧ ∀ x ∈ s, Inside μ x ∧ p.eval x = 0 ∧ p.rootMultiplicity x = 1 := by
  obtain ⟨s,c,hr,hc⟩ := sign_product μ p hp.ne_zero
  have sub : s ⊆ p.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).mpr (hr x hx).2)
  have h1 := card_le_card sub
  have h2 := p.roots.toFinset_card_le
  have h3 := p.card_roots'
  have h4 : k ≤ s.card := by
    by_contra! h
    have hl : (changes s).degree < k := by
      apply degree_le_natDegree.trans_lt
      unfold changes
      rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero i)]
      simpa using h
    have he := ho _ hl
    obtain ⟨j,hj⟩ := witness μ hp.ne_zero (hd ▸ hs)
    have e : 0 < ∑ i, c * (p.eval (μ.node i) * (changes s).eval (μ.node i)) := by
      refine sum_pos' ?_ ⟨j,mem_univ _,hc j hj⟩
      intro i _
      by_cases hi : p.eval (μ.node i) = 0
      · simp [hi]
      exact (hc i hi).le
    rw [← mul_sum, he, mul_zero] at e
    exact lt_irrefl _ e
  have hn : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  refine ⟨s,by omega,fun x hx => ⟨(hr x hx).1,(hr x hx).2,?_⟩⟩
  rw [← count_roots]
  exact Multiset.count_eq_one_of_mem hn (Multiset.mem_toFinset.mp (sub hx))

def weight (s : Finset ℝ) (x : ℝ) := ∑ i, (Lagrange.basis s id x).eval (μ.node i)

theorem exactness (hk : 0 < k) {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = k)
    (ho : IsOrth μ p k) {s : Finset ℝ} (hs : s.card = k)
    (hr : ∀ x ∈ s, p.eval x = 0) (f : ℝ[X]) (hf : f.natDegree ≤ 2*k-1) :
    ∑ i, f.eval (μ.node i) = ∑ x ∈ s, weight μ s x * f.eval x := by
  let r := f %ₘ p
  let q := f /ₘ p
  have he (x : ℝ) : f.eval x = r.eval x + p.eval x * q.eval x := by
    simpa only [eval_add, eval_mul] using congrArg (eval x) (modByMonic_add_div f p).symm
  have hq : q.degree < k := by
    apply degree_le_natDegree.trans_lt
    unfold q
    rw [natDegree_divByMonic _ hp, hd]
    exact_mod_cast (show f.natDegree - k < k by omega)
  have hrem : r.degree < s.card := by
    rw [hs, ← hd, ← degree_eq_natDegree hp.ne_zero]
    exact degree_modByMonic_lt _ hp
  have hL := Lagrange.eq_interpolate (v := id) (Set.injOn_id _) hrem
  rw [Lagrange.interpolate_apply] at hL
  have hval (t : ℝ) : r.eval t = ∑ x ∈ s, f.eval x * (Lagrange.basis s id x).eval t := by
    have e := congrArg (eval t) hL
    simp only [eval_finsetSum, eval_mul, eval_C, id_eq] at e
    refine e.trans (sum_congr rfl fun x hx => ?_)
    rw [he x, hr x hx, zero_mul, add_zero]
  calc
    _ = ∑ i, r.eval (μ.node i) := by
      simp_rw [he, sum_add_distrib, ho q hq, add_zero]
    _ = _ := by
      simp_rw [hval]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, mul_comm]
      rfl


theorem weight_pos (hs : k < (supp μ).card) {s : Finset ℝ} (hc : s.card = k)
    (he : ∀ f : ℝ[X], f.natDegree ≤ 2*k-1 →
      ∑ i, f.eval (μ.node i) = ∑ x ∈ s, weight μ s x * f.eval x) (x : ℝ) (hx : x ∈ s) :
    0 < weight μ s x := by
  let f := Lagrange.basis s id x
  have hn : f ≠ 0 := Lagrange.basis_ne_zero (Set.injOn_id _) hx
  have hd : f.natDegree = k-1 := (Lagrange.natDegree_basis (Set.injOn_id _) hx).trans (by rw [hc])
  have hk : 0 < s.card := card_pos.mpr ⟨x,hx⟩
  have hp := sq_pos μ hn (by omega)
  have eq := he (f^2) (natDegree_pow_le.trans (by omega))
  simp only [eval_pow] at eq
  rw [eq, sum_eq_single_of_mem x hx] at hp
  · have hf : f.eval x = 1 := Lagrange.eval_basis_self (Set.injOn_id _) hx
    simpa [hf] using hp
  intro y hy hyx
  have hf : f.eval y = 0 := Lagrange.eval_basis_of_ne (v := id) (Ne.symm hyx) hy
  simp [hf]

theorem total {s : Finset ℝ}
    (he : ∀ f : ℝ[X], f.natDegree ≤ 2*k-1 →
      ∑ i, f.eval (μ.node i) = ∑ x ∈ s, weight μ s x * f.eval x) :
    ∑ x ∈ s, weight μ s x = (n:ℝ) := by
  simpa using (he 1 (by simp)).symm

end Orth
open Orth
variable {κ : ℝ} {n k : ℕ}

theorem exists_quadrature_orth (μ : Input κ n) (hk : 0 < k) :
    ∃ ν : Rule κ n, Admissible μ ν k ∧ Matches μ ν (2*k-1) := by
  rcases le_or_gt (supp μ).card k with hs|hs
  · obtain ⟨ν,hν,h⟩ := merge μ hs
    exact ⟨ν,hν,h _⟩
  obtain ⟨p,hp,hd,ho⟩ := orthogonal μ hs
  obtain ⟨s,hc,hr⟩ := simple_roots μ hs hp hd ho
  have he := exactness μ hk hp hd ho hc (fun x hx => (hr x hx).2.1)
  have hb : ∀ x ∈ s, x ∈ Set.Icc 1 κ := by
    intro x hx
    obtain ⟨i,j,hi,hj⟩ := (hr x hx).1
    exact ⟨(μ.bounds i).1.trans hi.le, hj.le.trans (μ.bounds j).2⟩
  obtain ⟨ν,hν,h⟩ := pack μ s hc.le (weight μ s) hb (weight_pos μ hs hc he) (total μ he)
  refine ⟨ν,hν,fun j hj => ?_⟩
  rw [Rule.moment, Rule.moment, h]
  have hh := he (Polynomial.X^j) (by simpa using hj)
  simp only [Rule.sum, Input.rule, one_mul, Polynomial.eval_pow, Polynomial.eval_X] at hh ⊢
  exact hh

theorem quadrature_one_error (ρ ν : Rule κ n) :
    max (dProj ρ ν) (dRect ρ ν) ≤ min 1 (3 * Real.exp (-Real.log (5/4)/8)) := by
  have he : 1 ≤ 3 * Real.exp (-Real.log (5/4)/8) := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)
    linarith [Real.add_one_le_exp (-Real.log (5/4)/8)]
  rw [min_eq_left he]
  apply max_le
  · exact ciSup_le fun _ => ciSup_le fun _ => dK_le_one _ _ _
  apply ciSup_le
  intro x
  apply ciSup_le
  intro y
  unfold Rule.rectCDF
  open MeasureTheory in
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
       (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
end Spectral


namespace Spectral.Orth
open Polynomial Matrix
variable {κ : ℝ} {n k : ℕ} (μ : Input κ n)

def vand (k : ℕ) : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => μ.node i ^ (j:ℕ)

theorem gram_entry (i j : Fin k) :
    ((vand μ k)ᵀ * vand μ k) i j = ∑ l, μ.node l ^ ((i:ℕ)+(j:ℕ)) := by
  simp [Matrix.mul_apply, vand, pow_add]

theorem gram_matrix_pos (hs : k < (supp μ).card) : ((vand μ k)ᵀ * vand μ k).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [gram_entry, gram_entry, star_trivial, add_comm]
  intro x hx
  let p := (degreeLTEquiv ℝ k).symm x
  have hn : p ≠ 0 := by simpa [p] using hx
  have he (i : Fin n) : (vand μ k *ᵥ x) i = p.val.eval (μ.node i) := by
    rw [eval_eq_sum_degreeLTEquiv p.property]
    simp [p, vand, Matrix.mulVec, dotProduct, mul_comm]
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold dotProduct
  simp_rw [he]
  exact gram_pos μ hs p hn

end Spectral.Orth
