import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnEvaluationShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationCommuting
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReadingLink
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSplitting
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledSectionRank

/-! # The shear counts and corner bound in the coordinates of a local reading

Start with a resolved action A in the original field basis. The
scaled section of the local reading proves full rank of U. Thus
the same splitting data t work in the coordinates specified by U,
even when its inverse has denominators at the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open PackedRectangle (rationalReading readingExponent reading_link scaledEvaluation
  constantShearCounts evaluation_smith_corner)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockMatrices (subMat)
open RationalDetectingBlock (splitCost)
open RationalLocalSmith (smithL smithLinv)
open RationalMatrixValuation (scaled_section_rank bound)
open RationalPrimeSplitting (resolved summand inBasis basis_intertwines resolved_inBasis)
open RationalRadicalConjugacy (responseExp compress)
open RationalSlicedFrame (responsePrecision precision_loss)
open RationalSmithCut (cut)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k r m h E u L A U V W t : PTm n}

theorem reading_precision (p r K m h e : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (r+one) (responsePrecision (readingExponent p r K m h) e k) :=
  le_trans (add_le_add₂ (le_add_left _ _) (le_trans hk
    (le_trans (le_add_left _ _) (le_add_left _ _)))) (precision_loss _ _ _)

theorem reading_shear (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (out : Γ ⊢[PRAAx] resolved E u A m h t)
    (he : let K := inBasis A U m h
      Γ ⊢[PRAAx] le (splitCost p (summand K m h t) m h) e)
    (row : let l := readingExponent p r (inBasis A U m h) m h
      Γ ⊢[PRAAx] unitBasisEigenrow p (responsePrecision l e k) E u h L)
    (read : let l := readingExponent p r (inBasis A U m h) m h
      Γ ⊢[PRAAx] rationalReading p (responsePrecision l e k) m (rationalEvaluation m h u L A) r U V W) :
    let K := inBasis A U m h
    let P := scaledEvaluation p e m h u L (summand K m h t)
    let b := cut p P m (e+(e+k))
    let d := monus m b
    let X := smithAction p k P W m zero b
    let Y := smithAction p k P W m b d
    let H := pw p (responseExp p K m h t)
    let B := subMat (smithLinv p P m m) zero zero m b
    let C := subMat (smithL p P m m) b zero d m
    Γ ⊢[PRAAx] (le one b ⋏ lt b m ⋏ constantShearCounts p (pw p k) b d X Y H) ⋏
      bound p (compress C B W m d b) d b (ZT.ofNat (e+k)) := by
  have prec := reading_precision p r (inBasis A U m h) m h e hk
  have hu := (scaled_section_rank hp prec read.andE₂.andE₂.andE₂.andE₁).andE₁
  ipra_obtain ⟨ha,split⟩ := resolved_inBasis field.andE₁ mem out hu
  ipra_obtain ⟨ik,iw,link⟩ := reading_link hp row (basis_intertwines A h hu) read
  exact .andI (evaluation_shear_counts hp hk field row ha split he ik iw link)
    (evaluation_smith_corner hp hk field row ha split he ik iw link)

#print axioms reading_precision
#print axioms reading_shear

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
