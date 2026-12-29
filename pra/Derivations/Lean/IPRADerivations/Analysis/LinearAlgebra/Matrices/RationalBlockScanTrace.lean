import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStepTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic

/-! # Weighted trace of a field-linear projector

Each pivot contributes the trace of the scalar in the regular representation.
For an idempotent, the final retraction can be replaced under the trace by
the original projector because it commutes with the scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20800

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra

open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat
  subst_isRatField subst_isBlockAlgMat)
open RationalBlockTriangular (matMul_zero_right)
open RationalDivision (multiply_zero_left rationalEq_trans rationalEq_of_eq)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_zero)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A W m u v h i : PTm n}

theorem start_weightedCount (A W u v h : PTm n) :
    Γ ⊢[PRAAx] weightedCount A W u v h (scan A u v h zero) := by
  ipra_rw [scan_zero] using [subst_weightedCount]
  unfold weightedCount
  dsimp only
  ipra_rw [fst_pair,snd_pair] using [subst_rationalEq,subst_matTrace,subst_matMul,
    subst_multiply,subst_natCode]
  let d := u*h
  have empty := matMul_zero_right (Γ := Γ) d (v*h) d A
  have z := matEq_trans (matMul_congr_right (blockMetric W u h) d d d empty)
    (matMul_zero_right d d d _)
  exact rationalEq_of_eq ((matTrace_congr_matEq z).eqTrans
    ((matTrace_zero d).eqTrans (multiply_zero_left (matTrace W h)).eqSymm))

theorem scan_weightedCount (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hw : Γ ⊢[PRAAx] inRegAlg E a h W)
    (hi : Γ ⊢[PRAAx] le i v) :
    Γ ⊢[PRAAx] weightedCount A W u v h (scan A u v h i) := by
  ipra_binduct_upto i using [subst_weightedCount,subst_scan]
  · exact start_weightedCount _ _ _ _ _
  · ipra_step [ih,hj] with [field,ha,hw,hi] using
      [subst_weightedCount,subst_scan,subst_isRatField,subst_isBlockAlgMat,subst_inRegAlg]
    have lt := le_trans hj hi
    ipra_rw [scan_succ] using [subst_weightedCount]
    exact advance_weightedCount field ha hw lt (invariant field ha (le_of_lt lt)) ih

theorem weighted_trace_retraction {C T : PTm n}
    (q : Γ ⊢[PRAAx] idempotent A m)
    (fix : Γ ⊢[PRAAx] matEq (matMul (matMul A C m m m) A m m m) A m m)
    (comm : Γ ⊢[PRAAx] matEq (matMul T A m m m) (matMul A T m m m) m m) :
    Γ ⊢[PRAAx] matTrace (matMul T A m m m) m ≐
      matTrace (matMul T (matMul A C m m m) m m m) m := by
  unfold idempotent at q
  refine (matTrace_congr_matEq (matMul_replace_right T m fix)).eqSymm.eqTrans ?_
  ipra_mat_trace [matEq_symm comm,q]

theorem weighted_trace_count (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a m m h A) (q : Γ ⊢[PRAAx] idempotent A (m*h))
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul (blockMetric W m h) A (m*h) (m*h) (m*h)) (m*h))
      (multiply (natCode (count A m m h)) (matTrace W h)) := by
  have fix := fixes_all (invariant field ha (le_refl m)).andE₂.andE₁
  have comm := reg_commute (isRatField_comm field) hw ha
  exact rationalEq_trans (rationalEq_of_eq (weighted_trace_retraction q fix comm))
    (scan_weightedCount field ha hw (le_refl m))

#print axioms start_weightedCount
#print axioms scan_weightedCount
#print axioms weighted_trace_retraction
#print axioms weighted_trace_count

end LeanProofs.IPRA.Analysis.RationalBlockRank
