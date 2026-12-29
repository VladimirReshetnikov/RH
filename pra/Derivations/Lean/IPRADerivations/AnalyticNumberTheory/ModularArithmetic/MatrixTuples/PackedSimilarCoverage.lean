import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResolvedFamily
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSimilarReadings
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitCompanion

/-! # Coverage of every integral unit in a listed similarity class

First compare the chosen representative to the listed member by
the finite signature. Then use exact similarity to transport the
cleared polynomial traces to the new matrix. The target and the
change of basis enter none of the precision bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 28800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockTrace (blockSimilarity sameTraces_trans)
open RationalMatrixAlgebra (integralRect)
open RationalCyclicAction (sameTraces)
open RationalMatrixHorner (companionCoefficients nestingBound)
open RationalMatrixValuation (traceSignature subst_traceSignature)
open RationalPrimeSplitting (resolved_of_sameTraces coef deg)
open RationalSignedInteger (natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2}
  {p a s E m h u R L i x K V W : PTm n}

theorem resolvedFamily.count_of_transfer (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) (hi : Γ ⊢[PRAAx] lt i L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h)) (mk : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (digits : let key := fun A => traceSignature p (pieceDepth a) m (m+a) (rationalEvaluation m h u R A)
      Γ ⊢[PRAAx] key (inst2 G i x) ≐ key K)
    (transfer : ∀ t : PTm n, (Γ ⊢[PRAAx] isBlockAlgMat E u (deg t) one h (coef t)) →
      (Γ ⊢[PRAAx] le (nestingBound (m*h) (deg t)) (m+a)) →
      let op := fun A => clearedMonic (relationScale p h t) A m h t
      Γ ⊢[PRAAx] sameTraces (op (inst2 G i x)) (op K) (m*h))
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m (rationalEvaluation m h u R K)) ≐ one) :
    Γ ⊢[PRAAx] splitCount companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) (rationalEvaluation m h u R K) ≐ one := by
  let w := readingContext p a m h u R x
  let j := splitOwner (localFamily G) p a m L w i
  let t := inst2 H j x
  have k := le_trans (le_add_right _ _) prec
  have hs := le_trans (pieceDepth_pos a) k
  have tab := resolvedFamily.accepted hp field prec row hm fam depth
  ipra_obtain ⟨ib,mb,_⟩ := resolvedFamily.row fam hi
  have iv := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ik
  refine splitCount_of_key hp (acceptedTable.integrals tab) hi iv unit ?_ ?_
  · unfold splitKey
    ipra_rw [localFamily_at G p a m h u R x i] using [subst_traceSignature]
    exact digits
  ipra_obtain ⟨hj,key,_⟩ := splitOwner_spec (localFamily G) p a m w hi
  ipra_obtain ⟨width,high,deep,long⟩ := sharedDepth.bounds hj hi depth
  ipra_obtain ⟨ia,ma,out⟩ := resolvedFamily.row fam hj
  have dim : Γ ⊢[PRAAx] le m (succ (m+a)) := le_trans (le_add_right m a) (le_succ_self _)
  have e := sameTraces_of_relation hp hs k field row ia ib ma mb out.andE₁ deep dim long
    (localFamily_key key)
  have tr := sameTraces_trans e (transfer t out.andE₁ long)
  have ok := resolved_of_sameTraces field hm (relationScale_pos h t hp) out mk tr
  have test := resolved_reading hp field prec row hm ik mk ok width tr high dim
    (le_trans (mul_le_mul_right _ (Common.succ_pred_le _)) long)
  dsimp only [splitData]
  ipra_rw [sharedTests_at G H p a m h u R x j] using [subst_polynomialChoice,subst_fstT,subst_sndT]
  ipra_rw* [fst_pair,snd_pair] using [subst_polynomialChoice,subst_fstT,subst_sndT]
  exact test.andE₂

theorem resolvedFamily.similarCount (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) (hi : Γ ⊢[PRAAx] lt i L)
    (ik : Γ ⊢[PRAAx] integralRect p K (m*h) (m*h)) (mk : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (sim : Γ ⊢[PRAAx] blockSimilarity E u m h (inst2 G i x) K V W)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m (rationalEvaluation m h u R K)) ≐ one) :
    Γ ⊢[PRAAx] splitCount companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) (rationalEvaluation m h u R K) ≐ one := by
  have k := le_trans (le_add_right _ _) prec
  ipra_obtain ⟨ib,mb,_⟩ := resolvedFamily.row fam hi
  refine resolvedFamily.count_of_transfer hp field prec row hm fam depth hi ik mk ?_ ?_ unit
  · exact traceSignature_of_similarity (m+a) hp (le_trans (pieceDepth_pos a) k) k field row ib ik mb mk sim
  intro t coeff _long
  exact blockSimilarity.monic_traces (natCode (relationScale p h t)) field coeff sim

#print axioms resolvedFamily.count_of_transfer
#print axioms resolvedFamily.similarCount

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
