import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSmithShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationResponse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProjectorVisibility

/-! # From a field splitting to a radical row test

A normalized row and an integral representative V of the action
suffice. The cut, compressed actions and common multiplier are
determined before the translating frame is specified. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open PackedRectangle (scaledEvaluation integral_scaledEvaluation responsePrecision_pos
  evaluation_all_responses evaluation_projector visible_split constantShearCounts)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDetectingBlock (splitCost clear_both)
open RationalEntryExpansion (cleared)
open RationalInnerInverse (inRows)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (modAt lowerAt)
open RationalPrimeSplitting (summand resolved)
open RationalRadicalConjugacy (responseExp)
open RationalSignedInteger (natCode)
open RationalSlicedFrame (responsePrecision precision_square)
open RationalSmithCut (cut)
open RationalSplitColumn (unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k e l E u h L m K t V g : PTm n}

theorem evaluation_shear_counts (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p (responsePrecision l e k) E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (he : Γ ⊢[PRAAx] le (splitCost p (summand K m h t) m h) e)
    (iw : Γ ⊢[PRAAx] cleared p l K (m*h) (m*h))
    (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (link : Γ ⊢[PRAAx] modAt p (responsePrecision l e k) (scaledEvaluation p l m h u L K)
      (scaleMat (natCode (pw p l)) V m m) m m) :
    let A := scaledEvaluation p e m h u L (summand K m h t)
    let b := cut p A m (e+(e+k))
    let r := monus m b
    let W := smithAction p k A V m zero b
    let T := smithAction p k A V m b r
    let H := pw p (responseExp p K m h t)
    Γ ⊢[PRAAx] le one b ⋏ lt b m ⋏ constantShearCounts p (pw p k) b r W T H := by
  have ia := (clear_both hp he).andE₁.andE₁
  have a := integral_scaledEvaluation hp row ia
  have resp := evaluation_all_responses hp hk field.andE₁ row mem out ia iw link
  ipra_obtain ⟨_,member,sq,_,live,proper⟩ := out
  have proj := evaluation_projector hp (responsePrecision_pos l e hk) field.andE₁ row ia member sq
  have prec := precision_square (Γ := Γ) l e k
  have v := visible_split hp hk (le_trans (le_add_right _ _) prec) field row member live proper he
  exact smith_shear_counts hp hk a iv (lowerAt prec proj) v.andE₁ v.andE₂ resp

theorem evaluation_shear_rows (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p (responsePrecision l e k) E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (he : Γ ⊢[PRAAx] le (splitCost p (summand K m h t) m h) e)
    (iw : Γ ⊢[PRAAx] cleared p l K (m*h) (m*h))
    (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (link : Γ ⊢[PRAAx] modAt p (responsePrecision l e k) (scaledEvaluation p l m h u L K)
      (scaleMat (natCode (pw p l)) V m m) m m)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p m one)) :
    let A := scaledEvaluation p e m h u L (summand K m h t)
    let b := cut p A m (e+(e+k))
    let r := monus m b
    let W := smithAction p k A V m zero b
    let T := smithAction p k A V m b r
    let H := pw p (responseExp p K m h t)
    let d := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) (shearTranslate p m b g (pw p k) W T H) d d d := by
  ipra_obtain ⟨lo,hi,counts⟩ := evaluation_shear_counts hp hk field row mem out he iw iv link
  exact shearTranslate_rows_of_counts counts lo hi hg

#print axioms evaluation_shear_counts
#print axioms evaluation_shear_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
