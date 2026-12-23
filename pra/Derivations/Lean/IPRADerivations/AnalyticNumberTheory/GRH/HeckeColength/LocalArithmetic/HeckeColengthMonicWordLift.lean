import IPRADerivations.Algebra.PolynomialWords.MonicWordLift
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor

/-! # Evaluate the source determinant with the prescribed monic relation -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordLift

open_ipra exports
open HeckeColengthMonicTensor (selectedRawDeterminantFromMonic subst_selectedRawDeterminantFromMonic)

set_option autoImplicit false

variable {k : ℕ}

/-- The source determinant computation with prescribed monic relation
and multiplication tensor at the same prime-power precision. -/
def selectedRawDeterminantFromPrime (p h d S v W : PTm k) : PTm k :=
  selectedRawDeterminantFromMonic (pw p h) d (prescribedMonicWord p h d) S v W

ipra_subst selectedRawDeterminantFromPrime
  [subst_selectedRawDeterminantFromMonic, subst_prescribedMonicWord]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordLift
