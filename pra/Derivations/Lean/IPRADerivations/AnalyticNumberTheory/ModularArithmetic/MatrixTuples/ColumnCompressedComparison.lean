import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotCompression
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSampleTrace
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformDistance

/-! # The original trace comparison from two operator compressions

Use the same tested residue and simultaneous group index on
both sides. Each sign may have its own scale, dimension, maps
and number of regular copies. -/

set_option autoImplicit false
set_option maxHeartbeats 1660000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (deepLifts listedLiftArgs subst_listedLiftArgs traceTable actionArgs
  subst_actionArgs coarseIntegral subst_coarseIntegral keyCount subst_keyCount)
open RationalDivision (subtract_congr)
open RationalFiniteSum (near subst_near)
open RationalMatrixAverages (differenceTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : PTm 2}
  {q p d f j r t a h c U m y l X S D b V e z s Y P Q i T : PTm n}

theorem slotCompression.difference
    (pos : Γ ⊢[PRAAx] slotCompression A q p d f j r t a h c U m y l X S D)
    (neg : Γ ⊢[PRAAx] slotCompression B q p d f j r t a h b V e z s Y P Q)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] coarseIntegral deepLifts (differenceTable (traceTable A) (traceTable B))
      q d (keyCount q a d h) (listedLiftArgs q a d h)
      (pairT (actionArgs c U m y) (actionArgs b V e z)) (tupleDual q d i) ≐
      fixedTrace q p d f l s X Y j r t i :=
  (coarseIntegral.difference _ _ _ _ _ _ _ _ _ _).eqTrans
    (subtract_congr (slotCompression.trace pos hi) (slotCompression.trace neg hi))

theorem slotCompression.coarse (ht : Γ ⊢[PRAAx] le one T)
    (pos : Γ ⊢[PRAAx] slotCompression A q p d f j r t a h c U m y l X S D)
    (neg : Γ ⊢[PRAAx] slotCompression B q p d f j r t a h b V e z s Y P Q) :
    Γ ⊢[PRAAx] coarseComparison deepLifts (differenceTable (traceTable A) (traceTable B))
      q p d f l s X Y j r t (keyCount q a d h) (listedLiftArgs q a d h)
      (pairT (actionArgs c U m y) (actionArgs b V e z)) T := by
  unfold coarseComparison
  ipra_enter [hi] with [ht,pos,neg] using [subst_slotCompression,subst_near,subst_fixedTrace,
    subst_coarseIntegral,subst_keyCount,subst_listedLiftArgs,subst_pairT,subst_actionArgs,subst_tupleDual]
  exact near.of_eq ht (slotCompression.difference pos neg hi).eqSymm

#print axioms slotCompression.difference
#print axioms slotCompression.coarse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
