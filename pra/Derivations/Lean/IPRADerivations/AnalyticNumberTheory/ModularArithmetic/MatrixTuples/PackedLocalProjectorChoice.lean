import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProjectorVisibility
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceCodes
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeSplitting

/-! # Choosing a shear frame from a specialized field projector

The normalized row must preserve the square relation at twice the
piece depth. Once a candidate is known, its plane transfers at the
piece depth itself. Thus a local polynomial can use a shorter reading
of the scaled projector and need only agree with it modulo that power. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 25600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalDetectingBlock (splitCost clear_both)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixHorner (scalarHorner)
open RationalMatrixValuation (modAt symmAt lowerAt)
open RationalPrimeSplitting (summand resolved)
open RationalSlicedFrame (strongPlane)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a k m A B s E u h L P K t V d y : PTm n}

theorem shearChoice_of_modAt (hp : Γ ⊢[PRAAx] prime p)
    (link : Γ ⊢[PRAAx] modAt p (a+(a+(a+k))) A B m m)
    (hit : Γ ⊢[PRAAx] lt (shearChoice p a k B m) (shearCandidateSize p a k m)) :
    Γ ⊢[PRAAx] lt (shearChoice p a k A m) (shearCandidateSize p a k m) := by
  ipra_obtain ⟨pos,proper,plane⟩ := shearChoice_hit hit
  refine lt_of_le_of_lt ?_ hit
  exact shearChoice_le (.andI pos (.andI proper (strongPlane.congr hp plane (symmAt hp link))))

theorem shearChoice_of_local_projector (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h P)
    (sq : Γ ⊢[PRAAx] idempotent P (m*h))
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (m*h) (m*h)) (m*h) (m*h)))
    (proper : Γ ⊢[PRAAx] neg (matEq P (identityMat (m*h)) (m*h) (m*h)))
    (cost : Γ ⊢[PRAAx] le (splitCost p P m h) a)
    (link : Γ ⊢[PRAAx] modAt p (pieceDepth a) A (scaledEvaluation p a m h u L P) m m) :
    Γ ⊢[PRAAx] lt (shearChoice p a (a+one) A m) (shearCandidateSize p a (a+one) m) := by
  have small := le_trans (le_add_right _ _) prec
  have hs := le_trans (pieceDepth_pos a) small
  have clear := (clear_both hp cost).andE₁.andE₁
  have ia := integral_scaledEvaluation hp row clear
  have proj := evaluation_projector hp hs field.andE₁ row clear mem sq
  have hk : Γ ⊢[PRAAx] le one (a+(a+one)) :=
    le_trans (le_add_left one a) (le_add_left _ a)
  have vis := visible_split hp hk small field row mem live proper cost
  exact shearChoice_of_modAt hp link
    (shearChoice_exists hp ia (lowerAt prec proj) vis.andE₁ vis.andE₂)

theorem polynomialChoice_of_resolved (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (cost : Γ ⊢[PRAAx] le (splitCost p (summand K m h t) m h) a)
    (link : Γ ⊢[PRAAx] modAt p (pieceDepth a) (scalarHorner F V m d y (succ d))
      (scaledEvaluation p a m h u L (summand K m h t)) m m) :
    Γ ⊢[PRAAx] lt (polynomialChoice F p a m d y V) (shearCandidateSize p a (a+one) m) := by
  ipra_obtain ⟨_,mem,sq,_,live,proper⟩ := out
  exact shearChoice_of_local_projector hp field prec row mem sq live proper cost link

#print axioms shearChoice_of_modAt
#print axioms shearChoice_of_local_projector
#print axioms polynomialChoice_of_resolved

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
