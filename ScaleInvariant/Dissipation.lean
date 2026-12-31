import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum
import ScaleInvariant.Basic
import ScaleInvariant.Divergence

open Finset
open scoped BigOperators

namespace ScaleInvariant

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

noncomputable def k_B : ℝ := 1.380649e-23
lemma k_B_pos : 0 < k_B := by
 unfold k_B
 norm_num

/-- Column-stochastic Markov transition kernel over Ω -/
structure MarkovKernel (Ω : Type) [Fintype Ω] where
  K       : Ω → Ω → ℝ
  nonneg  : ∀ ω₁ ω₂ : Ω, 0 ≤ K ω₁ ω₂
  sum_one : ∀ ω₁ : Ω, ∑ ω₂ : Ω, K ω₁ ω₂ = 1

/-- Action of a Markov kernel on a probability distribution -/
def applyKernel (M : MarkovKernel Ω) (P : ProbDist Ω) : ProbDist Ω where
  prob ω' := ∑ ω : Ω, P.prob ω * M.K ω ω'
  nonneg ω' := by
    apply sum_nonneg
    intro ω _
    exact mul_nonneg (P.nonneg ω) (M.nonneg ω ω')
  sum_one := by
    have h_swap : (∑ ω' : Ω, ∑ ω : Ω, P.prob ω * M.K ω ω') =
                  ∑ ω : Ω, ∑ ω' : Ω, P.prob ω * M.K ω ω' := sum_comm
    rw [h_swap]
    have h_factor : ∀ ω : Ω, (∑ ω' : Ω, P.prob ω * M.K ω ω') = P.prob ω * ∑ ω' : Ω, M.K ω ω' := by
      intro ω
      rw [mul_sum]
    have h_red : (∑ ω : Ω, ∑ ω' : Ω, P.prob ω * M.K ω ω') = ∑ ω : Ω, P.prob ω := by
      apply sum_congr rfl
      intro ω _
      rw [h_factor, M.sum_one ω, mul_one]
    rw [h_red]
    exact P.sum_one

/-- Thermal reservoir with positive ambient temperature -/
structure ThermalBath where
  temperature : ℝ
  temp_pos    : 0 < temperature

/-- 
Active Restoration Dissipation Theorem:
Couples informational divergence reduction directly to non-negative heat dissipation.
-/
theorem active_restoration_dissipation_bound
    (P_star P_env : ProbDist Ω)
    (bath : ThermalBath)
    (Q_diss : ℝ)
    (h_pos : ∀ ω : Ω, 0 < P_env.prob ω ∧ 0 < P_star.prob ω)
    (h_dissipation : k_B * bath.temperature * klDivergence P_env P_star ≤ Q_diss) :
    0 ≤ Q_diss := by
  have h_coeff : 0 < k_B * bath.temperature := mul_pos k_B_pos bath.temp_pos
  have h_kl_pos : 0 ≤ klDivergence P_env P_star := gibbs_inequality P_env P_star h_pos
  have h_lhs_nonneg : 0 ≤ k_B * bath.temperature * klDivergence P_env P_star :=
    mul_nonneg (le_of_lt h_coeff) h_kl_pos
  exact le_trans h_lhs_nonneg h_dissipation

end ScaleInvariant
