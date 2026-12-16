import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyBudget

/-! # Compress an operator and restore the identity on the complement

For an orthogonal projector Q the centered error of QAQ + (I − Q)
is Q(A − I)Q. Its squared Hilbert–Schmidt norm cannot increase. -/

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

def restored (Q A s : PTm n) :=
  matAdd (matMul (matMul Q A s s s) Q s s s) (matSub (identityMat s) Q s s) s s

theorem cancel_complement (X I Q s : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd X (matSub I Q s s) s s) I s s) (matSub X Q s s) s s := by
  let Y := matNeg Q s s
  let Z := matNeg I s s
  refine matEq_trans (matAdd_assoc X _ Z s s) (matAdd_congr_matEq (matEq_refl X s s) ?_)
  refine matEq_trans (matAdd_congr_matEq (matAdd_comm I Y s s) (matEq_refl Z s s)) ?_
  refine matEq_trans (matAdd_assoc Y I Z s s) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_refl Y s s) (matAdd_neg_cancel I s s))
    (matAdd_zero_right Y s s)

theorem restored_error (A : PTm n) {Q s : PTm n} (sq : Γ ⊢[PRAAx] matEq (matMul Q Q s s s) Q s s) :
    let I := identityMat s
    Γ ⊢[PRAAx] matEq (matMul (matMul Q (matSub A I s s) s s s) Q s s s)
      (matSub (restored Q A s) I s s) s s := by
  intro I
  refine matEq_trans (matMul_congr_left Q s s s (matMul_sub_right Q A I s s s)) ?_
  refine matEq_trans (matMul_sub_left _ _ Q s s s) ?_
  refine matEq_trans ?_ (matEq_symm (cancel_complement _ I Q s))
  exact matSub_congr_matEq (matEq_refl _ s s)
    (matEq_trans (matMul_congr_left Q s s s (matMul_id_right Q s s)) sq)

theorem restored_near {H Q A s b : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric H s) (pos : Γ ⊢[PRAAx] positivePivots H s)
    (sa : Γ ⊢[PRAAx] selfAdjoint H A s) (pr : Γ ⊢[PRAAx] orthProjector H Q s)
    (near : Γ ⊢[PRAAx] nearIdentity A s b) :
    Γ ⊢[PRAAx] nearIdentity (restored Q A s) s b := by
  have eq := restored_error A pr.andE₁
  have smaller := trace_sq_compression_le H Q _ s sym pos pr (selfAdjoint_sub sa (selfAdjoint_id H s))
  have tr := matTrace_congr_matEq (matMul_congr_matEq eq eq)
  exact transitive (multiply_monotone _ _ _ (natCode_nonnegative _)
    (rationalLE_congr tr (.eqRefl _) smaller)) near

#print axioms restored_near

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
