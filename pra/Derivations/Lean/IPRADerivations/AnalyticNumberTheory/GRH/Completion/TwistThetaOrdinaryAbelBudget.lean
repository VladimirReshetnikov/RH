import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistCharacterPowerBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.ProductBounds
import IPRADerivations.Foundations.PowerTactics

/-! The logarithmic cost of the direct ordinary Mellin head fits the
native detector budget on every scheduled width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelBudget

open_ipra
open TwistCharacterPowerBound (dyadicExponent dyadic_guards)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The width and conductor guards bound the dyadic index of the
conductor by a linear function of the detector base. -/
theorem conductor_index_budget (S g P : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hP : Γ ⊢[PRAAx] le one P)
    (base : Γ ⊢[PRAAx] le (pw two g) S) (conductor : Γ ⊢[PRAAx] le P (pw S (two*g))) :
    Γ ⊢[PRAAx] le (dyadicExponent P+two) (num 20*S) := by
  let j := dyadicExponent S
  let b := succ j
  let c := dyadicExponent P
  have geometry := dyadic_guards S (Common.pos_of_one_le hS)
  have high : Γ ⊢[PRAAx] le S (pw two b) :=
    le_congr (.eqRefl _) ((mul_comm two (pw two j)).eqTrans (pw_succ two j).eqSymm) geometry.andE₂
  have gSmall := le_of_pw_two_le (le_trans base high)
  have exp := (dyadic_guards P (Common.pos_of_one_le hP)).andE₁
  have poly : Γ ⊢[PRAAx] le (pw two c) (pw two (b*(two*g))) := by
    exact le_trans (le_trans exp conductor)
      (le_congr (.eqRefl _) (by ipra_pow_eq) (pw_le_pw (two*g) high))
  have logBound := le_of_pw_two_le poly
  have upper : Γ ⊢[PRAAx] le c (two*(b*b)) :=
    le_trans logBound (le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_left two (mul_le_mul_left b gSmall)))
  let J := succ (succ j)
  have square : Γ ⊢[PRAAx] le (J*J) (num 9*S) :=
    le_congr (by ipra_pow_eq) (by ipra_pow_eq)
      (TwistMomentLogBudget.log_power_of_dyadic_lower S j two Common.one_le_two geometry.andE₁)
  have twice := mul_le_mul_left two (le_trans (sq_le_sq (le_succ_self b)) square)
  exact le_trans (add_le_add_right two (le_trans upper twice)) (by ipra_le! with [hS])

/-- On the actual large widths, the complete head and one observation
unit cost at most one sixty-fourth of the square detector budget. -/
theorem head_cost_paid (S g P : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (large : Γ ⊢[PRAAx] le (pw two (num 50)) S)
    (base : Γ ⊢[PRAAx] le (pw two g) S) (conductor : Γ ⊢[PRAAx] le P (pw S (two*g))) :
    Γ ⊢[PRAAx] le (num 64*(num 320*(dyadicExponent P+two)+one)) (S*S) := by
  have hS := le_trans (pw_one_le Common.one_le_two (num 50)) large
  have logBound := conductor_index_budget S g P hS hP base conductor
  have near : Γ ⊢[PRAAx] le (num 409664) (num 524288) := by ipra_le!
  have wide : Γ ⊢[PRAAx] le (num 409664) S :=
    le_trans (le_congr (.eqRefl _) (by ipra_pow_eq) near)
      (le_trans (pw_le_pw_exp Common.one_le_two (by ipra_le! : Γ ⊢[PRAAx] le (num 19) (num 50))) large)
  have cost : Γ ⊢[PRAAx] le (num 64*(num 320*(dyadicExponent P+two)+one)) (num 409664*S) := by
    ipra_le! with [logBound, hS]
  exact le_trans cost (mul_le_mul_right S wide)

#print axioms conductor_index_budget
#print axioms head_cost_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryAbelBudget
