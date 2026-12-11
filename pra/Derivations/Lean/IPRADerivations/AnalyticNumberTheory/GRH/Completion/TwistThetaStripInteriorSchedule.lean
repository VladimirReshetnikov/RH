import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripNormalizationSchedule
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder
import IPRADerivations.Core.Division
import IPRADerivations.Core.InductTactics

/-! # Rounded dyadic gain on the target strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripInteriorSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaStripNormalizationSchedule (slopeIndex target_scale)
open GaussianRootSchedule (binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gainIndex (S k : PTm n) : PTm n := quo (num 6*slopeIndex S k) k

theorem gain_index_paid (S k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (k*gainIndex S k) (num 6*slopeIndex S k) :=
  Division.mul_quo_le (Common.pos_of_one_le hk)

private theorem slope_index_lower (S k : PTm n) (hS : Γ ⊢[PRAAx] le (pw two k) S) :
    Γ ⊢[PRAAx] le k (slopeIndex S k) := by
  let J := slopeIndex S k
  have positive := le_trans (pw_one_le Common.one_le_two k) hS
  have powerOne : Γ ⊢[PRAAx] pw S one ≐ S := by ipra_pow_eq
  have index : Γ ⊢[PRAAx] le one (k+num 4) := by ipra_le!
  have base : Γ ⊢[PRAAx] le S (pw S (k+num 4)) :=
    le_congr powerOne (.eqRefl _) (pw_le_pw_exp positive index)
  have ceiling : Γ ⊢[PRAAx] le (pw two k) (pw two J) :=
    le_trans hS (le_trans base (binary_length_correct _).andE₁)
  ipra_cases (lt_or_le J k) as [hlt, hle] with [ceiling]
  · let Δ := lt J k :: Γ
    have hJ : Δ ⊢[PRAAx] le one (pw two J) := pw_one_le Common.one_le_two J
    have plus : Δ ⊢[PRAAx] le (succ (pw two J)) (two*pw two J) := by ipra_le! with [hJ]
    have strict : Δ ⊢[PRAAx] lt (pw two J) (pw two (succ J)) :=
      le_congr (.eqRefl _) ((pw_succ two J).eqTrans (mul_comm _ _)).eqSymm plus
    exact le_lt_absurd _ (le_trans (pw_le_pw_exp Common.one_le_two hlt) ceiling) strict
  · exact hle

theorem gain_index_lower (S k : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hS : Γ ⊢[PRAAx] le (pw two k) S) :
    Γ ⊢[PRAAx] le (num 6) (gainIndex S k) :=
  Division.le_quo_of_mul_le (Common.pos_of_one_le hk)
    (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left (num 6) (slope_index_lower S k hS)))

/-- Rounding the linear exponent down and paying three additional dyadic
steps still leaves a gain of `2²⁰ S⁶` before the prefactor is applied. -/
theorem rounded_gain (S k : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hS : Γ ⊢[PRAAx] le (pw two k) S) :
    Γ ⊢[PRAAx] le (pw two (num 20)*pw S (num 6)) (pw two (monus (gainIndex S k) (num 3))) := by
  let J := slopeIndex S k
  let r := gainIndex S k
  let a := pw two (num 24)*pw S (num 6)
  let b := pw two (succ r)
  have split : Γ ⊢[PRAAx] le (num 6*J) (k*succ r) :=
    le_of_lt (Division.lt_mul_succ_quo (Common.pos_of_one_le hk))
  have raised : Γ ⊢[PRAAx] le (pw a k) (pw b k) :=
    le_trans (target_scale S k hS)
      (le_congr (.eqRefl _) (by ipra_pow_eq using [b]) (pw_le_pw_exp Common.one_le_two split))
  have cancel := RationalNonnegativePowerOrder.natural_power_order_reflect a b k hk raised
  have small : Γ ⊢[PRAAx] le (num 3) r := le_trans (by ipra_le!) (gain_index_lower S k hk hS)
  have index_eq : Γ ⊢[PRAAx] succ r ≐ num 4+monus r (num 3) :=
    (congrSucc (eq_add_of_le small)).eqTrans (by ipra_ring)
  have eq : Γ ⊢[PRAAx] b ≐ pw two (num 4)*pw two (monus r (num 3)) :=
    (congrAp2 powF index_eq (.eqRefl two)).eqTrans (pw_add two (num 4) (monus r (num 3)))
  apply RationalValueBounds.positive_cancel (c := pw two (num 4)) (pw_one_le Common.one_le_two _)
  exact le_congr (by ipra_pow_eq using [a]) eq cancel

#print axioms gain_index_paid
#print axioms rounded_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripInteriorSchedule
