import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedError
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFactoredMask

/-! # Applying a coded bit to a selected rational weight

Only the outer multiplier must be a bit. Multiplication may recode
the weight, so the conclusion compares rational values. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra

open LeanProofs.IPRA.Foundations.BooleanBits (Bit band)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply select)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (condVal_band natCode_selected)
open RationalSignedInteger (natCode)

theorem masked_product {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm n} (B v : PTm n)
    (ha : Γ ⊢[PRAAx] Bit A) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode A) (select B scalarZero v))
      (select (band A B) scalarZero v) :=
  rationalEq_trans (natCode_selected (select B scalarZero v) ha)
    (rationalEq_of_eq (condVal_band v B ha))

#print axioms masked_product

end LeanProofs.IPRA.Analysis.RationalFiberSum
