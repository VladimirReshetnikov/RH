import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureError
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSampleTrace

/-! # From a common expansion to the coarse comparisons

The representatives and the list of signatures are independent of
the tested tuple. The coefficients and the absolute error envelope
may depend on it. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis.RationalFiniteSum (subst_near)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureEstimate subst_signatureEstimate signaturePrefix subst_signaturePrefix
  listedWeights listedLiftArgs listedArgs readingContext deepLifts keyCount subst_coarseIntegral
  subst_listedLiftArgs subst_listedArgs subst_readingContext subst_keyCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G K F E W : PTm 2}
  {q p d f l s X Y j r t a h L u R x w N y g e T : PTm n}

def signatureEstimates (G K F E W : PTm 2) (q p d f l s X Y j r t a h L z w N y g e T : PTm n) :=
  let Q := Syn.shift q
  let M := Syn.shift d
  let B := fixedTrace Q (Syn.shift p) M (Syn.shift f) (Syn.shift l) (Syn.shift s)
    (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0)
  Fm.all (lt (var 0) (Tuple.total Q M one) ⟶
    signatureEstimate G K F E W Q (Syn.shift a) M (Syn.shift h) (Syn.shift L)
      (Syn.shift z) (Syn.shift w) (Syn.shift N) (Syn.shift y) (pairT (var 0) (Syn.shift g))
      (pairT (var 0) (Syn.shift e)) (tupleDual Q M (var 0)) B (Syn.shift T))

ipra_subst signatureEstimates [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_signatureEstimate,
  subst_fixedTrace,subst_pairT,subst_tupleDual]

theorem signatureEstimates.coarse (ht : Γ ⊢[PRAAx] le one T)
    (front : Γ ⊢[PRAAx] signaturePrefix G K q a d h L (readingContext q a d h u R x) N y)
    (est : Γ ⊢[PRAAx] signatureEstimates G K F E W q p d f l s X Y j r t a h L
      (readingContext q a d h u R x) w N y g e T) :
    Γ ⊢[PRAAx] coarseComparison deepLifts (listedWeights G W) q p d f l s X Y j r t
      (keyCount q a d h) (listedLiftArgs q a d h) (listedArgs L (readingContext q a d h u R x) w) T := by
  unfold coarseComparison
  ipra_enter [hi] with [ht,front] using [subst_signaturePrefix,subst_near,subst_fixedTrace,
    subst_coarseIntegral,subst_keyCount,subst_listedLiftArgs,subst_listedArgs,subst_readingContext,
    subst_tupleDual]
  have v := est.allOpen.wk.impE hi
  simp only [Syn.shift,subst_readingContext] at v
  exact signatureEstimate.coarse ht front v

#print axioms signatureEstimates.coarse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
