import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLocalProjectorChoice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceRankResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorReading
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuotientCount

/-! # Selecting a plane using only the field rank and a common scale

The input projector may vary within the characteristic class.
The precision bound uses only the dimension and the exponent
clearing the projector. The entries of the inverse of a nonzero
block no longer enter the choice. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalEntryExpansion (cleared)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixValuation (modAt lowerAt)
open RationalQuotientRemoval (count_pos count_lt)
open RationalSplitColumn (unitBasisEigenrow trace_scaled_projector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a s E u m h L P A : PTm n}

theorem shearChoice_of_rank (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] le m a)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h P)
    (sq : Γ ⊢[PRAAx] idempotent P (m*h))
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (m*h) (m*h)) (m*h) (m*h)))
    (proper : Γ ⊢[PRAAx] neg (matEq P (identityMat (m*h)) (m*h) (m*h)))
    (clear : Γ ⊢[PRAAx] cleared p a P (m*h) (m*h))
    (link : Γ ⊢[PRAAx] modAt p (pieceDepth a) A (scaledEvaluation p a m h u L P) m m) :
    Γ ⊢[PRAAx] lt (shearChoice p a (a+one) A m) (shearCandidateSize p a (a+one) m) := by
  have k := le_trans (le_add_right _ _) prec
  have hs := le_trans (pieceDepth_pos a) k
  have lo := (count_pos hh field mem).iffMpr live
  have hi := count_lt hh field mem sq proper
  have small := lt_of_le_of_lt (le_trans dim (le_add_right a (a+(a+one)))) (Valuation.lt_pw hp.andE₁ _)
  have proj := evaluation_projector hp hs field.andE₁ row clear mem sq
  have tr := trace_scaled_projector (pw p a) hp field mem sq (lowerAt k row.andE₂.andE₂.andE₁)
  have cut := traceSplit_of_rank_residue hp lo hi small (lowerAt prec proj) tr
  exact shearChoice_of_modAt hp link (traceSplit.choice hp (integral_scaledEvaluation hp row clear) cut)

#print axioms shearChoice_of_rank

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
