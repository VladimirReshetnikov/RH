import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnReadingShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMultiple
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearClosure

/-! # A closed family of shears from a local reading

Choose a common exponent a at least the response cost. Clearing
the projector at e ≥ a gives enough precision for the quadratic
term. The frame remains usable after every permitted move. -/

set_option autoImplicit false
set_option maxHeartbeats 1990000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open PackedRectangle (rationalReading readingExponent scaledEvaluation integral_scaledEvaluation
  evaluation_projector responsePrecision_pos visible_split shearCounts_power shearFrame)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockMatrices (subMat)
open RationalDetectingBlock (splitCost clear_both)
open RationalLocalSmith (smithL smithLinv)
open RationalMatrixValuation (scaled_section_rank lowerAt bound_mono)
open RationalPrimeSplitting (resolved summand inBasis resolved_inBasis)
open RationalRadicalConjugacy (responseExp)
open RationalSlicedFrame (responsePrecision precision_square smith_plane)
open RationalSmithCut (cut)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e a r m h E u L A U V W t : PTm n}

theorem reading_frame (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (out : Γ ⊢[PRAAx] resolved E u A m h t)
    (he : let K := inBasis A U m h
      Γ ⊢[PRAAx] le (splitCost p (summand K m h t) m h) e)
    (ha : let K := inBasis A U m h
      Γ ⊢[PRAAx] le (responseExp p K m h t) a)
    (hcost : Γ ⊢[PRAAx] le a e)
    (row : let l := readingExponent p r (inBasis A U m h) m h
      Γ ⊢[PRAAx] unitBasisEigenrow p (responsePrecision l e (a+one)) E u h L)
    (read : let l := readingExponent p r (inBasis A U m h) m h
      Γ ⊢[PRAAx] rationalReading p (responsePrecision l e (a+one)) m (rationalEvaluation m h u L A) r U V W) :
    let K := inBasis A U m h
    let P := scaledEvaluation p e m h u L (summand K m h t)
    let b := cut p P m (e+(e+(a+one)))
    let d := monus m b
    let S := smithL p P m m
    let J := smithLinv p P m m
    Γ ⊢[PRAAx] shearFrame p a e P m b W (subMat J zero zero m b) (subMat S zero zero b m)
      (subMat J zero b m d) (subMat S b zero d m) := by
  let K := inBasis A U m h
  let l := readingExponent p r K m h
  have hk := le_add_left (Γ := Γ) one a
  have prec := reading_precision p r K m h e hk
  have hu := (scaled_section_rank hp prec read.andE₂.andE₂.andE₂.andE₁).andE₁
  have hK := (resolved_inBasis field.andE₁ mem out hu).andE₂
  ipra_obtain ⟨_,member,sq,_,live,proper⟩ := hK
  have ip := (clear_both hp he).andE₁.andE₁
  have proj := evaluation_projector hp (responsePrecision_pos l e hk) field.andE₁ row ip member sq
  have hN := precision_square (Γ := Γ) l e (a+one)
  have v := visible_split hp hk (le_trans (le_add_right _ _) hN) field row member live proper he
  have data := smith_plane hp (integral_scaledEvaluation hp row ip) (lowerAt hN proj) v.andE₁ v.andE₂
  ipra_obtain ⟨counts,small⟩ := reading_shear hp hk field mem out he row read
  have common := shearCounts_power (le_trans hp.andE₁ (le_base_pw hk)) counts.andE₂.andE₂ ha
  have red := bound_mono (s := ZT.ofNat (a+(a+one))) (le_congr (add_zero _).eqSymm (add_zero _).eqSymm
    (add_le_add_right (a+one) hcost)) small
  exact .andI data.andE₁ (.andI data.andE₂.andE₁ (.andI data.andE₂.andE₂
    (.andI read.andE₂.andE₂.andE₁ (.andI red common))))

#print axioms reading_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
