module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory
namespace Spectral

structure Input (κ : ℝ) (n : ℕ) where
  positive : 0 < n
  node : Fin n → ℝ
  bounds : ∀ i, node i ∈ Set.Icc 1 κ

/-- Indexed atoms may coincide. The budget counts entries after any desired merging. -/
structure Rule (κ : ℝ) (n : ℕ) where
  size : ℕ
  node : Fin size → ℝ
  mass : Fin size → ℝ
  bounds : ∀ i, node i ∈ Set.Icc 1 κ
  positive : ∀ i, 0 < mass i
  total : ∑ i, mass i = (n : ℝ)

variable {κ : ℝ} {n : ℕ}

def Input.rule (μ : Input κ n) : Rule κ n where
  size := n
  node := μ.node
  mass _ := 1
  bounds := μ.bounds
  positive _ := one_pos
  total := by simp

def Admissible (_μ : Input κ n) (ν : Rule κ n) (k : ℕ) : Prop :=
  ν.size ≤ k

def Rule.sum (ρ : Rule κ n) (f : ℝ → ℝ) : ℝ :=
  ∑ i, ρ.mass i * f (ρ.node i)

def Rule.moment (ρ : Rule κ n) (j : ℕ) := ρ.sum (· ^ j)

def Matches (μ : Input κ n) (ν : Rule κ n) (degree : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ degree → μ.rule.moment j = ν.moment j

namespace Rule

variable (ρ : Rule κ n)

/-- mathlib uses rate, so scale 2 corresponds to rate 1/2. -/
def law : Measure (Fin ρ.size → ℝ) :=
  Measure.pi fun i => gammaMeasure (ρ.mass i / 2) (1 / 2)

def R (u : Fin ρ.size → ℝ) := ∑ i, u i
def Q (u : Fin ρ.size → ℝ) := ∑ i, ρ.node i * u i
def D (u : Fin ρ.size → ℝ) := ρ.Q u / ρ.R u

def cdf (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ρ.law.real {u | f (ρ.R u) (ρ.Q u) ≤ t}

def rectCDF (x y : ℝ) : ℝ :=
  ρ.law.real {u | ρ.R u ≤ x ∧ ρ.Q u ≤ y}

end Rule

def dK (ρ ν : Rule κ n) (f : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ t, |ρ.cdf f t - ν.cdf f t|

def dRect (ρ ν : Rule κ n) : ℝ :=
  ⨆ x, ⨆ y, |ρ.rectCDF x y - ν.rectCDF x y|

def dProj (ρ ν : Rule κ n) : ℝ :=
  ⨆ a : ℝ, ⨆ b : ℝ, dK ρ ν (fun r q => a * r + b * q)

inductive MetricKind where
  | rect
  | proj

def MetricKind.dist : MetricKind → Rule κ n → Rule κ n → ℝ
  | .rect => dRect
  | .proj => dProj

def Sufficient (kind : MetricKind) (κ ε : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∀ (n : ℕ) (μ : Input κ n),
    ∃ ν : Rule κ n, Admissible μ ν k ∧ kind.dist μ.rule ν ≤ ε

theorem sufficient_proj_of_uniform {ε : ℝ} {k : ℕ} (hk : 0 < k)
    (h : ∀ (n : ℕ) (μ : Input κ n), ∃ ν : Rule κ n, Admissible μ ν k ∧
      ∀ a b t : ℝ, |μ.rule.cdf (fun r q => a * r + b * q) t -
        ν.cdf (fun r q => a * r + b * q) t| ≤ ε) :
    Sufficient .proj κ ε k := by
  refine ⟨hk, fun n μ => ?_⟩
  obtain ⟨ν, hν, bound⟩ := h n μ
  exact ⟨ν, hν, ciSup_le fun a => ciSup_le fun b => ciSup_le (bound a b)⟩

open Classical in
def worstBudget {kind : MetricKind} {ε : ℝ}
    (h : ∃ k, Sufficient kind κ ε k) : ℕ := Nat.find h

open Classical in
theorem worstBudget_spec {kind : MetricKind} {ε : ℝ}
    (h : ∃ k, Sufficient kind κ ε k) :
    Sufficient kind κ ε (worstBudget h) ∧
    ∀ k, Sufficient kind κ ε k → worstBudget h ≤ k :=
  ⟨Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩

end Spectral
