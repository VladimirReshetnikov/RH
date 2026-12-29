import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotCompression

/-! # Exact trace comparison in a marked slot

The two signs can use different arguments for the trace identity.
Only their scalar values need to agree with the regular tests.
In particular a simultaneous compression supplies this identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 26800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (deepLifts listedLiftArgs subst_listedLiftArgs traceTable actionArgs
  subst_actionArgs coarseIntegral subst_coarseIntegral keyCount subst_keyCount)
open RationalDivision (subtract_congr)
open RationalMatrixAverages (differenceTable)
open RationalProjectedEnergy.Regular (shiftedTrace subst_shiftedTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : PTm 2}
  {q p d f j r t a h c U m y l X S D b V e z s Y i : PTm n}

def slotTraceAt (A : PTm 2) (q p d f j r t a h c U m y l X i : PTm n) :=
  coarseIntegral deepLifts (traceTable A) q d (keyCount q a d h)
    (listedLiftArgs q a d h) (actionArgs c U m y) (tupleDual q d i) ≐
      shiftedTrace q p d f l X (fixedIndex q p d f j r t i)

def exactSlotTrace (A : PTm 2) (q p d f j r t a h c U m y l X : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    slotTraceAt A (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift j) (Syn.shift r) (Syn.shift t) (Syn.shift a) (Syn.shift h)
      (Syn.shift c) (Syn.shift U) (Syn.shift m) (Syn.shift y) (Syn.shift l)
      (Syn.shift X) (var 0))

ipra_subst slotTraceAt [subst_coarseIntegral,subst_keyCount,subst_listedLiftArgs,
  subst_actionArgs,subst_tupleDual,subst_shiftedTrace,subst_fixedIndex]
ipra_subst exactSlotTrace [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_slotTraceAt]

theorem slotCompression.exactTrace
    (comp : Γ ⊢[PRAAx] slotCompression A q p d f j r t a h c U m y l X S D) :
    Γ ⊢[PRAAx] exactSlotTrace A q p d f j r t a h c U m y l X := by
  unfold exactSlotTrace
  ipra_enter [hi] with [comp] using [subst_slotCompression,subst_slotTraceAt]
  exact slotCompression.trace comp hi

theorem exactSlotTrace.difference
    (pos : Γ ⊢[PRAAx] exactSlotTrace A q p d f j r t a h c U m y l X)
    (neg : Γ ⊢[PRAAx] exactSlotTrace B q p d f j r t a h b V e z s Y)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] coarseIntegral deepLifts (differenceTable (traceTable A) (traceTable B))
      q d (keyCount q a d h) (listedLiftArgs q a d h)
      (pairT (actionArgs c U m y) (actionArgs b V e z)) (tupleDual q d i) ≐
      fixedTrace q p d f l s X Y j r t i := by
  ipra_specialize pos at i as first with [hi] using [exactSlotTrace,subst_slotTraceAt]
  ipra_specialize neg at i as second with [hi] using [exactSlotTrace,subst_slotTraceAt]
  exact (coarseIntegral.difference _ _ _ _ _ _ _ _ _ _).eqTrans (subtract_congr first second)

#print axioms slotCompression.exactTrace
#print axioms exactSlotTrace.difference

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
