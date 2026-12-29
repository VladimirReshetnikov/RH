import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOmissionComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSampleTrace

/-! # Common local classes for all coarse trace comparisons

Use one assignment of expanded terms to characteristic classes.
Only the weights and the two error bounds depend on the tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (subst_near)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (characteristicClasses subst_characteristicClasses signaturePrefix
  subst_signaturePrefix omissionEstimate subst_omissionEstimate listedWeights listedLiftArgs
  listedArgs readingContext deepLifts keyCount coarseTerms coarseArgs subst_coarseArgs
  subst_coarseIntegral subst_listedLiftArgs subst_listedArgs subst_readingContext subst_keyCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K C R W F D E : PTm 2}
  {q p d f l s X Y j r t a h L u v U x w N M g b e T : PTm n}

def omissionEstimates (G K C W F D E : PTm 2) (q d a h L z N M u w g b e T : PTm n) :=
  let Q := Syn.shift q
  let A := Syn.shift a
  let m := Syn.shift d
  let H := Syn.shift h
  let i := var 0
  let args := coarseArgs Q m (listedLiftArgs Q A m H) (Syn.shift w) (tupleDual Q m i)
  Fm.all (lt i (Tuple.total Q m one) ⟶
    omissionEstimate G K C (coarseTerms deepLifts W) F D E Q A m H (Syn.shift L) (Syn.shift z)
      (Syn.shift N) (Syn.shift M) (Syn.shift u) args (pairT i (Syn.shift g))
      (pairT i (Syn.shift b)) (pairT i (Syn.shift e)) (Syn.shift T))

ipra_subst omissionEstimates [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,
  subst_omissionEstimate,subst_coarseArgs,subst_listedLiftArgs,subst_tupleDual,subst_pairT]

theorem omissionEstimates.coarse (hp : Γ ⊢[PRAAx] prime q) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] le one T)
    (classes : Γ ⊢[PRAAx] characteristicClasses K C R q d N M u)
    (front : Γ ⊢[PRAAx] signaturePrefix G R q a d h L (readingContext q a d h v U x) M u)
    (raw : Γ ⊢[PRAAx] coarseComparison deepLifts W q p d f l s X Y j r t
      (keyCount q a d h) (listedLiftArgs q a d h) w (two*T))
    (est : Γ ⊢[PRAAx] omissionEstimates G K C W F D E q d a h L (readingContext q a d h v U x)
      N M u w g b e (two*T)) :
    Γ ⊢[PRAAx] coarseComparison deepLifts (listedWeights G W) q p d f l s X Y j r t
      (keyCount q a d h) (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h v U x) w) T := by
  unfold coarseComparison
  ipra_enter [hi] with [hp,hd,ht,classes,front] using [Fermat.subst_prime,
    subst_characteristicClasses,subst_signaturePrefix,subst_near,subst_fixedTrace,subst_coarseIntegral,
    subst_keyCount,subst_listedLiftArgs,subst_listedArgs,subst_readingContext,subst_tupleDual]
  have base := raw.allOpen.wk.impE hi
  have bounds := est.allOpen.wk.impE hi
  simp only [Syn.shift,subst_keyCount,subst_listedLiftArgs,PTm.subst_mul,InductTactics.subst_two] at base
  simp only [Syn.shift,subst_readingContext,PTm.subst_mul,InductTactics.subst_two] at bounds
  exact omissionEstimate.coarse hp hd ht classes front base bounds

#print axioms omissionEstimates.coarse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
