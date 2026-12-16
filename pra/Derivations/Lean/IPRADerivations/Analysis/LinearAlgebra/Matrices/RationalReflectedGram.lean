import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompressedIdentity

/-! # Reflection of a Gram operator about the identity

The map A ↦ I + (I − A) preserves the centered squared error.
An upper trace bound on the reflected map will give a lower bound
for the original map. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockTriangular (matAdd matNeg matAdd_congr_matEq matAdd_assoc matAdd_comm
  matAdd_neg_cancel matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matMul_sub_left matMul_sub_right matTrace_add)
open RationalMetricTraceInequalities (selfAdjoint_sub selfAdjoint_sandwich selfAdjoint_add
  orthProjector_complement trace_sq_compression_le trace_selfAdjoint_sq_mul_sq_nonneg)
open RationalAlgebra (multiply_congr)
open private matMul_congr_matEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right matMul_add_right)
open RationalBlockTriangular (matNeg_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)

def reflected (A s : PTm n) :=
  matAdd (identityMat s) (matSub (identityMat s) A s s) s s

theorem reflected_sum (A s : PTm n) :
    let I := identityMat s
    Γ ⊢[PRAAx] matEq (matAdd (reflected A s) A s s) (matAdd I I s s) s s := by
  intro I
  exact matEq_trans (matAdd_assoc _ _ _ s s)
    (matAdd_congr_matEq (matEq_refl I s s) (matAdd_sub_cancel I A s s))

theorem reflected_error (A s : PTm n) :
    let I := identityMat s
    Γ ⊢[PRAAx] matEq (matSub (reflected A s) I s s) (matNeg (matSub A I s s) s s) s s := by
  intro I
  let X := matSub I A s s
  have opp : Γ ⊢[PRAAx] matEq X (matNeg (matSub A I s s) s s) s s := by
    apply matEq_eq_matNeg_of_matAdd_zero
    refine matEq_trans (matEq_symm (matAdd_assoc X A (matNeg I s s) s s)) ?_
    exact matEq_trans (matAdd_congr_matEq (matAdd_sub_cancel I A s s) (matEq_refl _ s s))
      (matAdd_neg_cancel I s s)
  refine matEq_trans (matAdd_congr_matEq (matAdd_comm I X s s) (matEq_refl _ s s)) ?_
  refine matEq_trans (matAdd_assoc X I (matNeg I s s) s s) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ s s) (matAdd_neg_cancel I s s))
    (matEq_trans (matAdd_zero_right X s s) opp)

theorem neg_square (A s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matNeg A s s) (matNeg A s s) s s s) (matMul A A s s s) s s := by
  refine matEq_trans (matMul_neg_left _ _ s s s) ?_
  exact matEq_trans (matNeg_congr_matEq (matMul_neg_right A A s s s))
    (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel _ s s)))

theorem reflected_near {A s b : PTm n} (h : Γ ⊢[PRAAx] nearIdentity A s b) :
    Γ ⊢[PRAAx] nearIdentity (reflected A s) s b := by
  have e := reflected_error (Γ := Γ) A s
  have sq := matEq_trans (matMul_congr_matEq e e) (neg_square _ s)
  exact rationalLE_congr (multiply_congr (.eqRefl _) (matTrace_congr_matEq sq).eqSymm) (.eqRefl _) h

theorem reflected_trace (A C s : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.add (matTrace (matMul C (reflected A s) s s s) s)
      (matTrace (matMul C A s s s) s) ≐ RationalArithmetic.add (matTrace C s) (matTrace C s) := by
  let I := identityMat s
  have e := matEq_trans (matEq_symm (matMul_add_right (Γ := Γ) C (reflected A s) A s s s))
    (matMul_congr_right C s s s (reflected_sum A s))
  have same := matMul_id_right (Γ := Γ) C s s
  have eq := matEq_trans e (matEq_trans (matMul_add_right C I I s s s) (matAdd_congr_matEq same same))
  exact (matTrace_add _ _ s).eqSymm.eqTrans ((matTrace_congr_matEq eq).eqTrans (matTrace_add C C s))

#print axioms reflected_near
#print axioms reflected_trace

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
