module
public import Spectral.QuadratureOrth

@[expose] public noncomputable section
namespace Spectral.Fixed
open Finset Orth
variable {κ : ℝ} {n m p k q : ℕ}

/-- Entries counted from either end keep their original node and unit mass. -/
def Retains (μ : Input κ n) (ν : Rule κ n) (p : ℕ) : Prop :=
  2*p ≤ n ∧ 2*p ≤ ν.size ∧ ∀ i : Fin p,
    ∃ (l r : Fin n) (u v : Fin ν.size),
      l.val = i.val ∧ r.val + p = n + i.val ∧
      u.val = i.val ∧ v.val + p = ν.size + i.val ∧
      ν.node u = μ.node l ∧ ν.node v = μ.node r ∧ ν.mass u = 1 ∧ ν.mass v = 1

theorem unchanged (μ : Input κ n) (hp : 2*p ≤ n) (hk : n ≤ k) :
    Admissible μ μ.rule k ∧ Retains μ μ.rule p ∧ ∀ d, Matches μ μ.rule d := by
  refine ⟨hk, ⟨hp,hp,fun i => ?_⟩,fun _ _ _ => rfl⟩
  let l : Fin n := ⟨i.val,by omega⟩
  let r : Fin n := ⟨n-p+i.val,by omega⟩
  exact ⟨l,r,l,r,rfl,by unfold r; simp; omega,rfl,by change n-p+i.val+p=n+i.val; omega,
    rfl,rfl,rfl,rfl⟩

theorem interior (μ : Input κ m) (hm : StrictMono μ.node) (hq : 0 < q) (hlt : q < m) :
    ∃ ν : Rule κ m, ν.size = q ∧ StrictMono ν.node ∧
      (∀ i, Inside μ (ν.node i)) ∧ Matches μ ν (2*q-1) := by
  have hs : q < (supp μ).card := by
    rw [supp, card_image_of_injective _ hm.injective, card_univ, Fintype.card_fin]
    exact hlt
  obtain ⟨f,hf,hd,ho⟩ := orthogonal μ hs
  obtain ⟨s,hc,hr⟩ := simple_roots μ hs hf hd ho
  have he := exactness μ hq hf hd ho hc (fun x hx => (hr x hx).2.1)
  let e := s.orderEmbOfFin hc
  have hi (i : Fin q) : Inside μ (e i) := (hr _ (s.orderEmbOfFin_mem hc i)).1
  have hb (i : Fin q) : e i ∈ Set.Icc 1 κ := by
    obtain ⟨l,r,hl,hr'⟩ := hi i
    exact ⟨(μ.bounds l).1.trans hl.le, hr'.le.trans (μ.bounds r).2⟩
  have sum (g : ℝ → ℝ) : ∑ i, g (e i) = ∑ x ∈ s, g x :=
    (Fintype.sum_equiv (s.orderIsoOfFin hc).toEquiv _ (fun x => g x) (fun _ => rfl)).trans
      (sum_attach s g)
  let ν : Rule κ m := ⟨q,e,fun i => weight μ s (e i),hb,
    fun i => weight_pos μ hs hc he _ (s.orderEmbOfFin_mem hc i),
    (sum (weight μ s)).trans (total μ he)⟩
  refine ⟨ν,rfl,e.strictMono,hi,fun j hj => ?_⟩
  have hh := he (Polynomial.X^j) (by simpa using hj)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hh
  simp only [Rule.moment, Rule.sum, Input.rule, one_mul]
  exact hh.trans (sum (fun x => weight μ s x * x^j)).symm

def middle (μ : Input κ (p+(m+p))) (hm : 0 < m) : Input κ m where
  positive := hm
  node i := μ.node (Fin.natAdd p (Fin.castAdd p i))
  bounds _ := μ.bounds _

def join (μ : Input κ (p+(m+p))) (ρ : Rule κ m) : Rule κ (p+(m+p)) where
  size := p+(ρ.size+p)
  node := Fin.append (fun i => μ.node (Fin.castAdd (m+p) i))
    (Fin.append ρ.node (fun i => μ.node (Fin.natAdd p (Fin.natAdd m i))))
  mass := Fin.append (fun _ => 1) (Fin.append ρ.mass (fun _ => 1))
  bounds := by
    intro i
    refine Fin.addCases ?_ (Fin.addCases ?_ ?_) i
    · intro j; rw [Fin.append_left]; exact μ.bounds _
    · intro j; rw [Fin.append_right, Fin.append_left]; exact ρ.bounds _
    · intro j; rw [Fin.append_right, Fin.append_right]; exact μ.bounds _
  positive := by
    intro i
    refine Fin.addCases ?_ (Fin.addCases ?_ ?_) i
    · intro j; rw [Fin.append_left]; exact one_pos
    · intro j; rw [Fin.append_right, Fin.append_left]; exact ρ.positive _
    · intro j; rw [Fin.append_right, Fin.append_right]; exact one_pos
  total := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Fin.sum_univ_add (a := ρ.size) (b := p)]
    simp [ρ.total]


theorem join_retains (μ : Input κ (p+(m+p))) (ρ : Rule κ m) : Retains μ (join μ ρ) p := by
  refine ⟨by omega, by change 2*p ≤ p+(ρ.size+p); omega, fun i => ?_⟩
  refine ⟨Fin.castAdd (m+p) i, Fin.natAdd p (Fin.natAdd m i),
    Fin.castAdd (ρ.size+p) i, Fin.natAdd p (Fin.natAdd ρ.size i), ?_⟩
  simp [join]
  omega

theorem join_matches (μ : Input κ (p+(m+p))) (hm : 0 < m) (ρ : Rule κ m)
    {d : ℕ} (h : Matches (middle μ hm) ρ d) : Matches μ (join μ ρ) d := by
  intro j hj
  have hh := h j hj
  simp only [Rule.moment, Rule.sum, Input.rule, middle, one_mul] at hh
  simp only [Rule.moment, Rule.sum, Input.rule, join, one_mul]
  erw [Fin.sum_univ_add (a := p) (b := m+p), Fin.sum_univ_add (a := p) (b := ρ.size+p)]
  simp only [Fin.append_left, Fin.append_right, one_mul]
  rw [Fin.sum_univ_add (a := m) (b := p), Fin.sum_univ_add (a := ρ.size) (b := p)]
  simp only [Fin.append_left, Fin.append_right, one_mul]
  erw [hh]

theorem append_mono {f : Fin n → ℝ} {g : Fin m → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (h : ∀ i j, f i < g j) :
    StrictMono (Fin.append f g) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  · exact fun e => hf e
  · exact fun _ => h _ _
  · omega
  · intro e; exact hg (Nat.lt_of_add_lt_add_left e)

theorem join_mono (μ : Input κ (p+(m+p))) (hm : 0 < m) (ρ : Rule κ m)
    (hs : StrictMono μ.node) (ht : StrictMono ρ.node)
    (hi : ∀ i, Inside (middle μ hm) (ρ.node i)) : StrictMono (join μ ρ).node := by
  refine append_mono (n := p) (m := ρ.size+p) (f := fun i => μ.node (Fin.castAdd (m+p) i))
    (g := Fin.append ρ.node (fun i => μ.node (Fin.natAdd p (Fin.natAdd m i)))) ?_ ?_ ?_
  · intro i j h; exact hs h
  · apply append_mono ht
    · intro i j h; apply hs; simp only [Fin.lt_def, Fin.val_natAdd] at *; omega
    intro i j
    obtain ⟨_,r,_,hr⟩ := hi i
    exact hr.trans (hs (by simp [Fin.lt_def]; omega))
  intro i j
  induction j using Fin.addCases with
  | left l =>
    rw [Fin.append_left]
    obtain ⟨a,_,ha,_⟩ := hi l
    exact lt_trans (hs (by simp [Fin.lt_def]; omega)) ha
  | right r =>
    rw [Fin.append_right]
    exact hs (by simp [Fin.lt_def]; omega)


theorem compressed (μ : Input κ n) (hs : StrictMono μ.node)
    (hp : 2*p < k) (hk : k < n) :
    ∃ ν : Rule κ n, ν.size = k ∧ StrictMono ν.node ∧ Retains μ ν p ∧
      Matches μ ν (2*(k-2*p)-1) := by
  obtain ⟨m,hm⟩ : ∃ m, n = p+(m+p) := ⟨n-2*p,by omega⟩
  subst n
  have hm : 0 < m := by omega
  have ht : StrictMono (middle μ hm).node := by
    intro i j h
    apply hs
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at *
    omega
  obtain ⟨ρ,hsize,hmono,hi,he⟩ := interior (middle μ hm) ht
    (show 0 < k-2*p by omega) (by omega)
  exact ⟨join μ ρ, by change p+(ρ.size+p) = k; omega, join_mono μ hm ρ hs hmono hi,
    join_retains μ ρ, join_matches μ hm ρ he⟩

theorem no_room (μ : Input κ n) (hn : 2*p < n) (ν : Rule κ n)
    (hk : Admissible μ ν (2*p)) : ¬Retains μ ν p := by
  rintro ⟨_,hsize,h⟩
  unfold Admissible at hk
  have hw (j : Fin ν.size) : ν.mass j = 1 := by
    by_cases hj : j.val < p
    · obtain ⟨_,_,u,_,_,_,hu,_,_,_,hw,_⟩ := h ⟨j.val,hj⟩
      exact (Fin.ext (show j.val = u.val from hu.symm) : j = u) ▸ hw
    obtain ⟨_,_,_,v,_,_,_,hv,_,_,_,hw⟩ := h ⟨j.val-p,by omega⟩
    have he : j = v := Fin.ext (by simp only at hv; omega)
    rw [he,hw]
  have ht := ν.total
  simp only [hw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
  have : ν.size = n := by exact_mod_cast ht
  omega

theorem exists_fixed (μ : Input κ n) (hs : StrictMono μ.node)
    (hn : 2*p ≤ n) (hk : 2*p ≤ k) :
    (∃ ν : Rule κ n, Admissible μ ν k ∧ Retains μ ν p ∧ StrictMono ν.node ∧
      Matches μ ν (2*(k-2*p)-1)) ↔ n ≤ k ∨ 2*p < k := by
  constructor
  · rintro ⟨ν,ha,hr,_⟩
    by_contra! h
    exact no_room μ (p := p) (by omega) ν (by unfold Admissible at *; omega) hr
  intro h
  rcases le_or_gt n k with hl|hl
  · obtain ⟨ha,hr,he⟩ := unchanged μ hn hl
    exact ⟨μ.rule,ha,hr,hs,he _⟩
  obtain ⟨ν,hv,ht,hr,he⟩ := compressed μ hs (show 2*p < k by omega) hl
  exact ⟨ν,hv.le,hr,ht,he⟩

end Spectral.Fixed
