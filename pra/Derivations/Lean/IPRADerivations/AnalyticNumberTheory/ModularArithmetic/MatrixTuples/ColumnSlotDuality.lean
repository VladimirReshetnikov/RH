import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnExactSlotTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDualTraceTransfer

/-! # Dual transfer from the identity fibre

To use inverse slot lifts, let their deep actions carry one
rectangular map to a second one times the transposed regular
action. The two maps may differ because the other coordinates
are held fixed in that regular action. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 30200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth multiplicativeAction commutingTest identityOperator
  subst_signatureDepth subst_multiplicativeAction subst_commutingTest subst_identityOperator
  coarseIntegral)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalMatrixAverages (test_factor_dual)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t a h c U m y l X H D T i : PTm n}

def slotDualRow (A : PTm 2) (q p d f j r t a h m y l H T i : PTm n) :=
  let k := l*Simultaneous.total q p d f
  matEq (matMul (inst2 A (slotLift q d a h i) y) H m m k)
    (matMul T (transpose (fixedAction q p d f j r t l i) k k) m k k) m k

ipra_subst slotDualRow [subst_matEq,subst_matMul,subst_inst2,subst_slotLift,subst_transpose,
  subst_fixedAction,Simultaneous.subst_total]

def slotLinks (A : PTm 2) (q p d f j r t a h m y l E R : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    slotDualRow A (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift j) (Syn.shift r) (Syn.shift t) (Syn.shift a) (Syn.shift h)
      (Syn.shift m) (Syn.shift y) (Syn.shift l) (Syn.shift E) (Syn.shift R) (var 0))

ipra_subst slotLinks [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_slotDualRow]

def slotDuality (A : PTm 2) (q p d f j r t a h c U m y l X H D T : PTm n) :=
  let k := l*Simultaneous.total q p d f
  matEq (matMul U (identityOperator A q d a h c m y) m m m) (matMul H D m k m) m m ⋏
  matEq (matMul D T k m k) (transpose X k k) k k ⋏
  slotLinks A q p d f j r t a h m y l H T

ipra_subst slotDuality [subst_matEq,subst_matMul,
  subst_identityOperator,subst_transpose,Simultaneous.subst_total,subst_slotLinks]

theorem slotDuality.traceAt (hf : Γ ⊢[PRAAx] field q d)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (dual : Γ ⊢[PRAAx] slotDuality A q p d f j r t a h c U m y l X H D T)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] slotTraceAt A q p d f j r t a h c U m y l X i := by
  ipra_obtain ⟨src,tgt,rows⟩ := dual
  ipra_specialize rows at i as row with [hi] using [slotLinks,subst_slotDualRow]
  have e := matTrace_congr_matEq (slotOperator.tested c hf act comm hi)
  unfold slotTraceAt
  exact (coarseIntegral.trace _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (e.eqTrans (test_factor_dual src tgt row))

theorem slotDuality.exactTrace (hf : Γ ⊢[PRAAx] field q d)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (dual : Γ ⊢[PRAAx] slotDuality A q p d f j r t a h c U m y l X H D T) :
    Γ ⊢[PRAAx] exactSlotTrace A q p d f j r t a h c U m y l X := by
  unfold exactSlotTrace
  ipra_enter [hi] with [hf,act,comm,dual] using [subst_field,subst_multiplicativeAction,
    subst_commutingTest,subst_signatureDepth,subst_ap2,subst_slotDuality,subst_slotTraceAt]
  exact slotDuality.traceAt hf act comm dual hi

#print axioms slotDuality.traceAt
#print axioms slotDuality.exactTrace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
