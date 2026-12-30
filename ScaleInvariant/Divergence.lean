import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ScaleInvariant.Basic

open Finset
open scoped BigOperators

namespace ScaleInvariant

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Kullback-Leibler divergence (relative entropy) on the finite simplex -/
noncomputable def klDivergence (P Q : ProbDist Ω) : ℝ :=
  ∑ ω : Ω, if P.prob ω = 0 then 0 else P.prob ω * Real.log (P.prob ω / Q.prob ω)

/-- Elementary logarithmic inequality: x - y ≤ x * ln(x / y) for positive reals -/
lemma log_div_ineq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  have h_div_pos : 0 < y / x := div_pos hy hx
  have h_log := Real.log_le_sub_one_of_pos h_div_pos
  have h_inv : Real.log (x / y) = - Real.log (y / x) := by
    rw [← Real.log_inv, inv_div]
  rw [h_inv]
  have h_step : x * (- Real.log (y / x)) = - (x * Real.log (y / x)) := by ring
  rw [h_step]
  have h_mul := mul_le_mul_of_nonpos_left h_log (le_of_lt (neg_lt_zero.mpr hx))
  calc
    x - y = -x * ((y / x) - 1) := by
      have : -x * (y / x) = -y := by
        rw [neg_mul, mul_div_cancel₀ y (ne_of_gt hx)]
      linarith
    _ ≤ -x * Real.log (y / x) := h_mul
    _ = - (x * Real.log (y / x)) := by ring

/-- Gibbs' Inequality: D_KL(P || Q) ≥ 0 for strictly positive distributions -/
theorem gibbs_inequality
    (P Q : ProbDist Ω)
    (h_pos : ∀ ω : Ω, 0 < P.prob ω ∧ 0 < Q.prob ω) :
    0 ≤ klDivergence P Q := by
  unfold klDivergence
  have h_pointwise : ∀ ω ∈ (univ : Finset Ω),
      P.prob ω - Q.prob ω ≤ (if P.prob ω = 0 then 0 else P.prob ω * Real.log (P.prob ω / Q.prob ω)) := by
    intro ω _
    have hx := (h_pos ω).1
    have hy := (h_pos ω).2
    have h_ne : P.prob ω ≠ 0 := ne_of_gt hx
    simp only [h_ne, if_false]
    exact log_div_ineq hx hy

  have h_sum_le := sum_le_sum h_pointwise
  have h_sum_diff : ∑ ω : Ω, (P.prob ω - Q.prob ω) = (∑ ω : Ω, P.prob ω) - (∑ ω : Ω, Q.prob ω) :=
    sum_sub_distrib
  rw [P.sum_one, Q.sum_one, sub_self] at h_sum_diff
  exact le_trans (le_of_eq h_sum_diff.symm) h_sum_le

end ScaleInvariant
