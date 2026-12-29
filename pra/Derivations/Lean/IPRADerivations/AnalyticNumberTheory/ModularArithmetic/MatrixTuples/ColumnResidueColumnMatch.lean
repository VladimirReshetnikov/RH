import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueDualTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnExactSlotTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotIndex
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveTraces

/-! # Exact marked traces from one coarse column

For a regular tuple table the trace test reduces to comparison
with the indicated rows of the shifted column. Only the sampled
operator needs to be transposed. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth signatureDepth_pos subst_signatureDepth kernelWeight subst_kernelWeight)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalMatrixAverages (traceColumn traceColumn_at subst_traceColumn)
open RationalProjectedEnergy.Regular (shiftedColumn subst_shiftedColumn shiftedColumn_trace)
open RationalTranslatedRank (tupleAction tupleTable subst_tupleTable tuple_preserves)
open RationalCyclicAction (trace_code_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f l j r t X a h z : PTm n}

def residueColumn (c : PTm 2) (q d a h z : PTm n) :=
  let Q := pw q (signatureDepth a d h)
  let D := Tuple.total q d one
  let C := coarseRead Q q d (tupleTable c Q d one z)
  traceColumn tupleAction D (transpose C D D) D (pairT D (Tuple.args q d one))

ipra_subst residueColumn [subst_traceColumn,subst_transpose,subst_coarseRead,subst_tupleTable,
  Tuple.subst_total,Tuple.subst_args,subst_pairT,subst_ap2,subst_signatureDepth]

def residueColumnMatch (c : PTm 2) (q p d f l j r t X a h z : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    rationalEq (cell (residueColumn c (Syn.shift q) (Syn.shift d) (Syn.shift a) (Syn.shift h)
      (Syn.shift z)) (var 0) zero)
      (cell (shiftedColumn (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
        (Syn.shift l) (Syn.shift X)) (fixedIndex (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
        (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0)) zero))

ipra_subst residueColumnMatch [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_rationalEq,
  subst_cell,subst_residueColumn,subst_shiftedColumn,subst_fixedIndex]

theorem residueColumnMatch.iff_exact (c : PTm 2)
    (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f)) :
    let Q := pw q (signatureDepth a d h)
    Γ ⊢[PRAAx] Fm.iff (residueColumnMatch c q p d f l j r t X a h z)
      (exactSlotTrace residueProgram q p d f j r t a h (kernelWeight q d a h)
        (tupleTable c Q d one z) (Tuple.total Q d one) (pairT Q d) l X) := by
  dsimp only [Fm.iff]
  refine .andI ?_ ?_
  all_goals
    ipra_enter [given] with [hf,hp,hj,hr,ht]
    dsimp only [exactSlotTrace,residueColumnMatch]
    ipra_enter [hi] with [hf,hp,hj,hr,ht,given] using [subst_exactSlotTrace,subst_residueColumnMatch,
      subst_field,subst_slotTraceAt,subst_kernelWeight,
      subst_tupleTable,subst_signatureDepth,subst_ap2,Tuple.subst_total,PTm.subst_monus,subst_pairT,
      subst_rationalEq,subst_cell,subst_residueColumn,subst_shiftedColumn,subst_fixedIndex]
    ipra_scope i sh Δ shifting [q,d,a,h,z,l,X]
    have hQ := le_trans hf.andE₁ (le_base_pw (signatureDepth_pos a' d' h'))
    have tr := residue_dual_trace a' h' hf hi (tuple_preserves c d' one z' hQ)
    let Q := pw q' (signatureDepth a' d' h')
    let D := Tuple.total q' d' one
    let C := coarseRead Q q' d' (tupleTable c Q d' one z')
    have lhs := traceColumn_at (Γ := Δ) tupleAction (transpose C D D) D
      (pairT D (Tuple.args q' d' one)) hi
    have rhs := shiftedColumn_trace l' X' hf.andE₁ hp (fixedIndex_lt hf.andE₁ hp hj hr ht hi)
    ipra_specialize given at i as e with [hi] using [exactSlotTrace,residueColumnMatch,subst_slotTraceAt,
      subst_rationalEq,subst_cell,subst_residueColumn,subst_shiftedColumn,subst_fixedIndex]
  · exact tr.eqTrans (trace_code_eq (rationalEq_trans (rationalEq_of_eq lhs.eqSymm) (rationalEq_trans e rhs)))
  · exact rationalEq_trans (rationalEq_of_eq (lhs.eqTrans (tr.eqSymm.eqTrans e))) (rationalEq_symm rhs)

#print axioms residueColumnMatch.iff_exact

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
