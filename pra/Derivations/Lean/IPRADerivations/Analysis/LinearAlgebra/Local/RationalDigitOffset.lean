import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTranslatedLine
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitBox
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitTranslation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # Recover the offset from a translated column

The fine column differs from the offset column by c times an
integral column. Only the offset word needs an upper bound. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalDigitColumns

open_ipra
open LeanProofs.IPRA.Foundations
open RationalMatrixAlgebra
open RationalAffineDeterminant (integer_translate)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (rectKey rectKey_same)
open RationalMatrixTraceAndProjectors (matSub_eq_of_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C d L c r : PTm n}

theorem integer_refined (L c w r : PTm n) (hC : Γ ⊢[PRAAx] integerRect C d one) :
    Γ ⊢[PRAAx] integerRect (refined C d L c w r) d one :=
  integer_translate (integer _ _ _) (integer_scale c hC)

theorem offset (w : PTm n) (hC : Γ ⊢[PRAAx] integerRect C d one)
    (hL : Γ ⊢[PRAAx] le one L) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] lt r (pw c d)) :
    Γ ⊢[PRAAx] rectKey (refined C d L c w r) d one c ≐ r := by
  have delta := matSub_eq_of_add (split_refined C d w r hL hc) (matEq_refl _ _ _)
  exact (rectKey_same hc (integer_refined _ _ _ _ hC) (integer _ _ _)
    (integer_translate (integer _ _ _) hC) delta).eqTrans (rectKey_column hc hr)

#print axioms integer_refined
#print axioms offset

end LeanProofs.IPRA.Analysis.RationalDigitColumns
