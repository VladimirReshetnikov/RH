import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueDualTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnExactSlotTrace

/-! # Reading the marked trace on the coarse quotient

A commuting operator at the deeper modulus only has to agree with
the normalized character table after passing to the coarse quotient.
Its other components do not enter the exact trace comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1840000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth subst_signatureDepth kernelWeight subst_kernelWeight)
open RationalMatrixAlgebra (matEq subst_matEq matMul_congr_right)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalMatrixTranspose (transpose_congr_matEq)
open RationalProjectedEnergy (subst_preserves)
open RationalProjectedEnergy.Regular (Span)
open RationalTranslatedRank (tupleAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t l X O : PTm n}

theorem slotTest.exactTrace (a h : PTm n) (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (op : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] RationalProjectedEnergy.preserves Span.columnActions X N (l*N) (RationalProjectedEnergy.Regular.data l N (Simultaneous.args q p d f)))
    (deep : let Q := pw q (signatureDepth a d h)
      let N := Tuple.total Q d one
      Γ ⊢[PRAAx] RationalProjectedEnergy.preserves tupleAction O N N (pairT N (Tuple.args Q d one)))
    (read : let Q := pw q (signatureDepth a d h)
      let D := Tuple.total q d one
      Γ ⊢[PRAAx] matEq (coarseRead Q q d O) (slotTest q p d f j r t l X) D D) :
    let Q := pw q (signatureDepth a d h)
    Γ ⊢[PRAAx] exactSlotTrace residueProgram q p d f j r t a h (kernelWeight q d a h)
      O (Tuple.total Q d one) (pairT Q d) l X := by
  dsimp only [exactSlotTrace]
  ipra_enter [hi] with [hf,hp,hj,hr,ht,op,deep,read] using [subst_field,subst_preserves,
    subst_signatureDepth,subst_ap2,PTm.subst_monus,subst_slotTraceAt,subst_kernelWeight,
    subst_pairT,Tuple.subst_total,Tuple.subst_args,Simultaneous.subst_total,Simultaneous.subst_args,
    RationalProjectedEnergy.Regular.subst_data,subst_matEq,subst_coarseRead,subst_slotTest]
  ipra_scope i sh Δ shifting [a,h,q,d]
  let D := Tuple.total q' d' one
  have step := matTrace_congr_matEq (matMul_congr_right (tupleOperator q' d' i) D D D
    (transpose_congr_matEq read))
  exact ipra_chain [residue_dual_trace a' h' hf hi deep, step, slotTest.trace hf.andE₁ hp hj hr ht hi op]

#print axioms slotTest.exactTrace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
