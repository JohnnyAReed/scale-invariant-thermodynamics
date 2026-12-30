import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace ScaleInvariant

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Probability distribution over a finite microstate space Ω -/
structure ProbDist (Ω : Type) [Fintype Ω] where
  prob    : Ω → ℝ
  nonneg  : ∀ ω : Ω, 0 ≤ prob ω
  sum_one : ∑ ω : Ω, prob ω = 1

/-- Deterministic coarse-graining pushforward operator R_* : P(Ω) → P(Ω) -/
def pushforward (R : Ω → Ω) (P : ProbDist Ω) : ProbDist Ω where
  prob ω' := ∑ ω : Ω, if R ω = ω' then P.prob ω else 0
  nonneg ω' := by
    apply sum_nonneg
    intro ω _
    split_ifs
    · exact P.nonneg ω
    · exact le_refl 0
  sum_one := by
    have h_swap : (∑ ω' : Ω, ∑ ω : Ω, if R ω = ω' then P.prob ω else 0) =
                  ∑ ω : Ω, ∑ ω' : Ω, if R ω = ω' then P.prob ω else 0 := sum_comm
    rw [h_swap]
    have h_inner : ∀ ω : Ω, (∑ ω' : Ω, if R ω = ω' then P.prob ω else 0) = P.prob ω := by
      intro ω
      rw [sum_ite_eq]
      simp only [mem_univ, if_true]
    have h_congr : (∑ ω : Ω, ∑ ω' : Ω, if R ω = ω' then P.prob ω else 0) = ∑ ω : Ω, P.prob ω := by
      apply sum_congr rfl
      intro ω _
      exact h_inner ω
    rw [h_congr]
    exact P.sum_one

/-- Monoid of renormalization scale factors -/
class MonoidScale (Scale : Type) extends Monoid Scale

/-- Dynamical scale-invariant system over a discrete probability simplex -/
structure ScaleInvariantSimplex (Ω : Type) (Scale : Type) [Fintype Ω] [DecidableEq Ω] [MonoidScale Scale] where
  renorm      : Scale → Ω → Ω
  renorm_id   : ∀ ω : Ω, renorm 1 ω = ω
  renorm_comp : ∀ (Λ₁ Λ₂ : Scale) (ω : Ω), renorm (Λ₁ * Λ₂) ω = renorm Λ₁ (renorm Λ₂ ω)

/-- Invariant macrostate attractor distribution (the target prior) -/
def IsInvariantAttractor {Scale : Type} [MonoidScale Scale]
    (sys : ScaleInvariantSimplex Ω Scale) (P_star : ProbDist Ω) : Prop :=
  ∀ Λ : Scale, pushforward (sys.renorm Λ) P_star = P_star

end ScaleInvariant
