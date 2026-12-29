import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedTraceCoverage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIntegral

/-! # Covering a sample list by a fixed family of block traces

Each sample selects a prototype and agrees with its first mh block
power traces. This comparison uses no local row or precision. Once
a row is chosen, the chart records count each sample exactly once. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 26200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockTrace (sameBlockTraces subst_sameBlockTraces)
open RationalMatrixAlgebra (integralRect subst_integralRect subst_wellFormedRect wellFormedRect_matMul)
open RationalMatrixHorner (companionCoefficients)
open RationalSplitColumn (unitBasisEigenrow subst_unitBasisEigenrow splitAtEveryPrecision
  subst_splitAtEveryPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H K J : PTm 2} {p a s E u m h R L x N y i : PTm n}

def matchingSample (G K J : PTm 2) (p E u m h L x y i : PTm n) :=
  let j := inst2 J i y
  let A := inst2 K i y
  lt j L ⋏ integralRect p A (m*h) (m*h) ⋏ isBlockAlgMat E u m m h A ⋏
    hasIntegralSection p A (m*h) ⋏ sameBlockTraces (inst2 G j x) A m h (m*h)

def matchingSupport (G K J : PTm 2) (p E u m h L x N y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ matchingSample G K J (Syn.shift p) (Syn.shift E)
    (Syn.shift u) (Syn.shift m) (Syn.shift h) (Syn.shift L) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst matchingSample [subst_inst2,subst_integralRect,subst_isBlockAlgMat,
  subst_hasIntegralSection,subst_sameBlockTraces]
ipra_subst matchingSupport [Syn.shift_subst,Syn.subst_shift,subst_matchingSample]

theorem matchingSupport.atIndex (support : Γ ⊢[PRAAx] matchingSupport G K J p E u m h L x N y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matchingSample G K J p E u m h L x y i := by
  ipra_elim support at i with [hi] using [matchingSupport,subst_matchingSample]

theorem matchingSupport.chartSupport (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a)
    (split : Γ ⊢[PRAAx] splitAtEveryPrecision p E u h)
    (support : Γ ⊢[PRAAx] matchingSupport G K J p E u m h L x N y) :
    Γ ⊢[PRAAx] chartSupport companionCoefficients (localFamily G) (sharedTests G H) (localFamily K)
      p a m L (readingContext p a m h u R x) N (readingContext p a m h u R y) := by
  unfold PackedRectangle.chartSupport
  ipra_enter [hi] with [hp,field,prec,row,hm,fam,depth,split,support] using [Fermat.subst_prime,
    subst_isRatField,subst_pieceDepth,subst_unitBasisEigenrow,subst_resolvedFamily,subst_sharedDepth,
    subst_splitAtEveryPrecision,subst_matchingSupport,subst_inst2,subst_readingContext,
    subst_wellFormedRect,subst_splitCount]
  ipra_rw [localFamily_at] using [subst_wellFormedRect,subst_splitCount]
  ipra_obtain ⟨hj,ik,mk,inv,eq⟩ := matchingSupport.atIndex support hi
  exact .andI (wellFormedRect_matMul _ _ _ _ _)
    (resolvedFamily.fixedCount hp field prec row hm fam depth hj ik mk split eq inv)

#print axioms matchingSupport.atIndex
#print axioms matchingSupport.chartSupport

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
