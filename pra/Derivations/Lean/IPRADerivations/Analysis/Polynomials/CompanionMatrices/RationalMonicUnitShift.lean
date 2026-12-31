import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCommutation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicOrbitProduct

/-! # Inverting a shift in a monic quotient

When the modulus divides X^(k+1) − 1, a shift by k powers undoes
multiplication by X. Commutativity lets an operator acting on the
right factor of a product act on the entire product.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge (monicList)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPowerFactorMonicQuotient (zeroRemainder)
open RationalMonicAction (action product)
open RationalMonicCommutation (commute)
open RationalMonicSplitProduct (productRemainder)
open RationalSquareComposition (same mul trans symm compose refl subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem undo_shift (F G H m k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F m) m k)
    (e : Γ ⊢[PRAAx] same (mul (orbitOperator F m one) (action F G m) m) (action F H m) m) :
    Γ ⊢[PRAAx] same (mul (orbitOperator F m k) (action F H m) m) (action F G m) m := by
  have first := trans (symm e) (shift_action F G m one hm hF hG)
  refine trans (compose (refl (orbitOperator F m k) m) first) ?_
  refine trans (shift_twice F G m one k hm hF hG) ?_
  have step : Γ ⊢[PRAAx] one + k ≐ succ k := (add_comm _ _).eqTrans (succ_eq_add_one k).eqSymm
  ipra_rw [step] using [subst_same,subst_atPower]
  exact period_action F G m k hm hF hG divides

theorem move_right (F G B D m T : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (e : Γ ⊢[PRAAx] same (mul T (action F G m) m) (action F B m) m) :
    Γ ⊢[PRAAx] same (mul T (action F (productRemainder F D G m) m) m)
      (action F (productRemainder F D B m) m) m := by
  have swap (H : PTm n) := trans (product F D H m hm len hF)
    (trans (commute F D H m) (symm (product F H D m hm len hF)))
  exact trans (compose (refl T m) (swap G))
    (trans (move_left F G B D m T hm len hF e) (symm (swap B)))

#print axioms undo_shift
#print axioms move_right

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
