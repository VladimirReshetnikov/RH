import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseOperator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceCompression

/-! # Compression of a coarse sum onto a marked regular slot

The same two rectangular maps serve every value of the marked
coordinate. Equality of the high operators is required only after
the away test. The lower test is its compression to the regular space. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (keyCount subst_keyCount deepLifts listedLiftArgs subst_listedLiftArgs
  coarseOperator subst_coarseOperator coarseIntegral traceTable actionArgs)
open RationalMatrixAlgebra (matMul subst_matMul matEq subst_matEq)
open RationalMatrixAverages (test_compression)
open RationalProjectedEnergy.Regular (leftSlotIndex subst_leftSlotIndex shiftedTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t a h c U m y l X S D i : PTm n}

def fixedIndex (q p d f j r t i : PTm n) :=
  let b := pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f
  leftSlotIndex q p d f (r*(Tuple.total q d one*b)+(i*b+t))

def fixedAction (q p d f j r t l i : PTm n) :=
  inst2 RationalProjectedEnergy.Regular.Span.columnActions (fixedIndex q p d f j r t i)
    (RationalProjectedEnergy.Regular.data l (Simultaneous.total q p d f) (Simultaneous.args q p d f))

def slotOperator (A : PTm 2) (q d a h c m y i : PTm n) :=
  coarseOperator deepLifts A q d (keyCount q a d h) (listedLiftArgs q a d h) c m y (tupleDual q d i)

ipra_subst fixedIndex [subst_leftSlotIndex,Tuple.subst_total,subst_ap2,PTm.subst_monus]
ipra_subst fixedAction [subst_inst2,subst_fixedIndex,RationalProjectedEnergy.Regular.subst_data,Simultaneous.subst_total,
  Simultaneous.subst_args]
ipra_subst slotOperator [subst_coarseOperator,subst_keyCount,subst_listedLiftArgs,subst_tupleDual]

def slotFactor (A : PTm 2) (q p d f j r t a h c U m y l S D i : PTm n) :=
  let k := l*Simultaneous.total q p d f
  let L := fixedAction q p d f j r t l i
  matEq (matMul U (slotOperator A q d a h c m y i) m m m)
    (matMul U (matMul S (matMul L D k k m) m k m) m m m) m m

def slotCompression (A : PTm 2) (q p d f j r t a h c U m y l X S D : PTm n) :=
  let k := l*Simultaneous.total q p d f
  matEq (matMul D (matMul U S m m k) k m k) X k k ⋏
    Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
      slotFactor A (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
        (Syn.shift j) (Syn.shift r) (Syn.shift t) (Syn.shift a) (Syn.shift h)
        (Syn.shift c) (Syn.shift U) (Syn.shift m) (Syn.shift y) (Syn.shift l)
        (Syn.shift S) (Syn.shift D) (var 0))

ipra_subst slotFactor [subst_matEq,subst_matMul,subst_slotOperator,subst_fixedAction,
  Simultaneous.subst_total]
ipra_subst slotCompression [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,
  Simultaneous.subst_total,Tuple.subst_total,subst_slotFactor]

theorem slotCompression.trace
    (comp : Γ ⊢[PRAAx] slotCompression A q p d f j r t a h c U m y l X S D)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] coarseIntegral deepLifts (traceTable A) q d (keyCount q a d h)
      (listedLiftArgs q a d h) (actionArgs c U m y) (tupleDual q d i) ≐
      shiftedTrace q p d f l X (fixedIndex q p d f j r t i) := by
  ipra_obtain ⟨low,high⟩ := comp
  ipra_specialize high at i as row with [hi] using [subst_slotFactor]
  exact (coarseIntegral.trace _ _ _ _ _ _ _ _ _ _ _).eqTrans (test_compression low row)

#print axioms slotCompression.trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
