import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPower

/-! Evaluate the literal power fold below the degree of the prescribed
monic polynomial. Only the final exponent needs a bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monomial_congr (F : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] coordinateVector F a ≐ coordinateVector F b := by
  ipra_congr (coordinateVector (var 0) (var 1) : PTm 2) with [.eqRefl F,h]

theorem lift_power_monomial (p F S H a k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hak : Γ ⊢[PRAAx] lt (a*k) F) :
    Γ ⊢[PRAAx] liftPower p F S H (coordinateVector F a) k ≐ coordinateVector F (a*k) := by
  ipra_induct_upto k using [subst_liftPower,subst_coordinateVector]
  · have hF := le_trans (Common.one_le_succ (a*k)) hak
    refine (product_fold_zero (var 1) _ _ _ _ _).eqTrans ?_
    refine (lift_unit_monomial p F S H hp hF).eqTrans ?_
    exact monomial_congr F (mul_zero a).eqSymm
  · ipra_step [ih,hi] with [hp,hak] using [Fermat.subst_prime,subst_liftPower,subst_coordinateVector]
    ipra_scope i sh Δ shifting [p,F,S,H,a]
    have bound := lt_congr (mul_succ a' i) (.eqRefl _) (lt_of_le_of_lt (mul_le_mul_left a' hi) hak)
    refine (product_fold_succ (var 1) _ _ _ _ i _).eqTrans ?_
    refine (product_congr _ _ _ ih (.eqRefl (coordinateVector F' a'))).eqTrans ?_
    refine (lift_mul_monomial p' F' S' H' (a'*i) a' hp bound).eqTrans ?_
    exact monomial_congr F' (mul_succ a' i).eqSymm

#print axioms monomial_congr
#print axioms lift_power_monomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
