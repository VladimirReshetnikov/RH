import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxArray
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerMatrix

/-! # Congruence of trace tests after matrix multiplication

The real and imaginary matrices act on the same input column. A
simultaneous change of representatives for both matrices and the
column preserves every slot test at the chosen modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.ZB (blockAction blockArgs block_mod)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_tests (R S U V f g : ZB) (L W T P K a b x y : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] ZB.matrixMod R U (L*phi P) W a b K)
    (hi : Γ ⊢[PRAAx] ZB.matrixMod S V (L*phi P) W a b K)
    (hv : Γ ⊢[PRAAx] ZB.sameMod f g W x y K) :
    Γ ⊢[PRAAx] Fm.iff
      (rowTests (blockAction R f) (blockAction S f) L T P K (blockArgs (phi P) W a x) η)
      (rowTests (blockAction U g) (blockAction V g) L T P K (blockArgs (phi P) W b y) η) :=
  rowTests_mod _ _ _ _ L T P K _ _ η hp hk
    (block_mod R U f g L (phi P) W a b x y K hk hr hv)
    (block_mod S V f g L (phi P) W a b x y K hk hi hv)

#print axioms matrix_tests

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
