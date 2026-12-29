import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReadingChange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledSectionClearing

/-! # Clearing both changes of basis from the reading exponents

If a bounds the two exponents of the scaled sections, the actual
changes of basis are p-integral after multiplication by p^a.
Their evaluated arrows then satisfy all the local comparison
equations without an extra denominator hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalEntryExpansion (cleared_tensorBasisChange)
open RationalMatrixValuation (scaled_section_product_cleared)
open RationalPrimeSplitting (summand inBasis tensorBasisChange)
open RationalSlicedFrame (arrowPair responsePrecision)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e s l m E u h L A t r U V W j X Y Z : PTm n}

theorem commonReading_change_of_le (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (responsePrecision l e (a+one)) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (x : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A t r U V W)
    (y : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A t j X Y Z)
    (hr : Γ ⊢[PRAAx] le r a) (hj : Γ ⊢[PRAAx] le j a) :
    let P := scaledEvaluation p e m h u L (summand (inBasis A U m h) m h t)
    let Q := scaledEvaluation p e m h u L (summand (inBasis A X m h) m h t)
    Γ ⊢[PRAAx] arrowPair p a e (a+one) m P Q W Z
      (scaledEvaluation p a m h u L (tensorBasisChange U X m h))
      (scaledEvaluation p a m h u L (tensorBasisChange X U m h)) := by
  ipra_obtain ⟨_,iu,iv,pr,sec⟩ := commonReading_section hp prec x
  ipra_obtain ⟨_,ix,iy,pj,sec'⟩ := commonReading_section hp prec y
  exact commonReading_change hp field prec row x y
    (cleared_tensorBasisChange h hp (scaled_section_product_cleared hp pj hj iu iy sec'))
    (cleared_tensorBasisChange h hp (scaled_section_product_cleared hp pr hr ix iv sec))

#print axioms commonReading_change_of_le

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
