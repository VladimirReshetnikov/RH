import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LogWeightBounds
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerReserve

/-! # Bounds for consecutive indices at double precision

For p ≥ 3 and j ≥ 2, j(j−1) < p^(j−1). After multiplying by
p^(j+1) this fits below p^(2d) through degree d. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation

open_ipra
open Primes (prime)


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem consecutive_lt_power (p j : PTm n) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hj : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] lt (pred j*j) (pw p (pred j)) := by
  let a := monus j two
  have repr : Γ ⊢[PRAAx] j ≐ succ (succ a) :=
    (eq_add_of_le hj).eqTrans (by unfold a; ipra_ring)
  have prev := (congrPred repr).eqTrans (pred_succ _)
  refine lt_congr (congrMul prev repr).eqSymm (congrAp2 powF prev.eqSymm (.eqRefl _)) ?_
  refine le_trans (le_of_eq_add (d := a) ?_) (LogWeight.quadratic_growth p a h₃)
  ipra_ring

theorem consecutive_scaled_lt (p d j : PTm n)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] le two j)
    (hd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] lt (j * pw p j * (p * pred j)) (pw p (d+d)) := by
  have pos : Γ ⊢[PRAAx] le one p := by ipra_le! with [h₃]
  have rep := Common.pos_of_one_le (le_trans Common.one_le_two hj)
  have expand := (congrAp2 powF rep (.eqRefl p)).eqTrans (pw_succ _ _)
  have low := consecutive_lt_power p j h₃ hj
  have factor := Common.one_le_mul _ _ pos (pw_one_le pos j)
  refine lt_of_lt_of_le ?_ (pw_le_pw_exp pos (Common.add_le_add hd hd))
  refine lt_congr (by ipra_ring) ?_ (Order.mul_lt_mul_right factor low)
  exact (mul_assoc _ _ _).eqSymm.eqTrans ((congrMul expand.eqSymm (.eqRefl _)).eqTrans
    (pw_add _ _ _).eqSymm)

#print axioms consecutive_lt_power
#print axioms consecutive_scaled_lt

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation
