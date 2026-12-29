import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReadingCommon
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReadingRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnReadingFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluatedArrowPair

/-! # A common precision for several local readings

The input precision and the exponent clearing the field actions
may exceed the costs of this particular reading. Use its own
threshold for the shear frame and retain the full precision for
comparison with another reading. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open ColumnFrames.PrimaryFamily (reading_precision reading_frame)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockMatrices (subMat)
open RationalDetectingBlock (splitCost subst_splitCost clear_both)
open RationalEntryExpansion (cleared)
open RationalLocalSmith (smithL smithLinv)
open RationalMatrixAlgebra
open RationalMatrixValuation (scaled_section_rank modAt)
open RationalPrimeSplitting (resolved subst_resolved summand subst_summand inBasis subst_inBasis
  basis_intertwines resolved_inBasis)
open RationalRadicalConjugacy (responseExp subst_responseExp)
open RationalSlicedFrame (responsePrecision precision_loss clearPower arrowPair)
open RationalSmithCut (cut)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation subst_rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e s l m E u h L A t r U V W : PTm n}

def commonReading (p a e s l m E u h L A t r U V W : PTm n) :=
  let K := inBasis A U m h
  isBlockAlgMat E u m m h A ⋏ resolved E u A m h t ⋏
    le (splitCost p (summand K m h t) m h) e ⋏ le (responseExp p K m h t) a ⋏
    le (readingExponent p r K m h) l ⋏
    rationalReading p s m (rationalEvaluation m h u L A) r U V W

ipra_subst commonReading [subst_inBasis,subst_isBlockAlgMat,subst_resolved,subst_splitCost,
  subst_summand,subst_responseExp,subst_readingExponent,subst_rationalReading,subst_rationalEvaluation]

theorem commonReading_data (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (responsePrecision l e (a+one)) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (h₀ : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A t r U V W) :
    let K := inBasis A U m h
    Γ ⊢[PRAAx] isBlockAlgMat E u m m h K ⋏ resolved E u K m h t ⋏
      cleared p e (summand K m h t) (m*h) (m*h) ⋏ cleared p l K (m*h) (m*h) ⋏
      modAt p s (scaledEvaluation p l m h u L K) (clearPower p l W m) m m := by
  dsimp only [commonReading] at h₀
  ipra_obtain ⟨mem,out,he,_,hl,read⟩ := h₀
  have min := reading_precision p r (inBasis A U m h) m h e (le_add_left (Γ := Γ) one a)
  have rank := (scaled_section_rank hp (le_trans min (responsePrecision_le hl prec))
    read.andE₂.andE₂.andE₂.andE₁).andE₁
  have hK := resolved_inBasis field.andE₁ mem out rank
  have link := reading_link_common hp row (basis_intertwines A h rank) read hl
  exact ipra_and [hK.andE₁,hK.andE₂,(clear_both hp he).andE₁.andE₁,link.andE₁,link.andE₂.andE₂]

theorem commonReading_frame (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (responsePrecision l e (a+one)) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (cost : Γ ⊢[PRAAx] le a e)
    (h₀ : Γ ⊢[PRAAx] commonReading p a e s l m E u h L A t r U V W) :
    let K := inBasis A U m h
    let P := scaledEvaluation p e m h u L (summand K m h t)
    let b := cut p P m (e+(e+(a+one)))
    let d := monus m b
    let S := smithL p P m m
    let J := smithLinv p P m m
    Γ ⊢[PRAAx] shearFrame p a e P m b W (subMat J zero zero m b) (subMat S zero zero b m)
      (subMat J zero b m d) (subMat S b zero d m) := by
  dsimp only [commonReading] at h₀
  ipra_obtain ⟨mem,out,he,ha,hl,read⟩ := h₀
  have pi := responsePrecision_le hl prec
  exact reading_frame hp field mem out he ha cost (unitBasisEigenrow_lower pi row)
    (rationalReading_lower pi read)

#print axioms commonReading_data
#print axioms commonReading_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
