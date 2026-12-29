import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommonCharacteristic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProperIdempotent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStablePolynomial

/-! # Transfer of a proper stable image by power traces

For two actions with the same power traces the characteristic polynomial
of the first annihilates both. Its companion gives a single polynomial of
degree below the dimension computing both stable projectors. Their traces
therefore agree, so a proper stable image on one side stays proper. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalCharacteristicVariation (coefficients characteristic_monic_annihilator
  common_characteristic)
open RationalCyclicAction (sameTraces)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (identityMat matEq)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_zero matTrace_id)
open RationalOrthogonalBasis (natCode_inj)
open RationalStableProjector (fitting fitting_idempotent)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m : PTm n}

namespace RationalIdempotentBasis

/-- A matrix with the trace of a proper idempotent is neither zero nor the identity. -/
theorem proper_of_same_trace (ha : Γ ⊢[PRAAx] idempotent A m)
    (eq : Γ ⊢[PRAAx] matTrace A m ≐ matTrace B m)
    (proper : Γ ⊢[PRAAx] neg (matEq A (zeroMat m m) m m) ⋏ neg (matEq A (identityMat m) m m)) :
    Γ ⊢[PRAAx] neg (matEq B (zeroMat m m) m m) ⋏ neg (matEq B (identityMat m) m m) := by
  have bounds := proper_rank ha proper
  have t := (trace ha).eqSymm.eqTrans eq
  refine .andI ?_ ?_
  · ipra_enter [z] with [bounds,t]
    apply (Common.ne_of_lt (a := zero) bounds.andE₁).impE
    exact natCode_inj (rationalEq_of_eq
      (t.eqTrans ((matTrace_congr_matEq z).eqTrans (matTrace_zero m))).eqSymm)
  · ipra_enter [id] with [bounds,t]
    apply (Common.ne_of_lt bounds.andE₂).impE
    exact natCode_inj (rationalEq_of_eq
      (t.eqTrans ((matTrace_congr_matEq id).eqTrans (matTrace_id m))))

#print axioms proper_of_same_trace

end RationalIdempotentBasis

namespace RationalMatrixHorner

theorem trace_fitting_of_sameTraces (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] matTrace (fitting A m) m ≐ matTrace (fitting B m) m := by
  have hd := le_of_lt (Common.pred_lt (Common.pos_of_one_le hm))
  exact ipra_chain [
    ← matTrace_congr_matEq (stable_polynomial hm (characteristic_monic_annihilator A m)),
    trace_scalarHorner_of_sameTraces companionCoefficients (stableData coefficients m (pairT A m)) h hd,
    matTrace_congr_matEq (stable_polynomial hm (common_characteristic h))]

theorem fitting_proper_of_sameTraces (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] sameTraces A B m)
    (proper : Γ ⊢[PRAAx] neg (matEq (fitting A m) (zeroMat m m) m m) ⋏
      neg (matEq (fitting A m) (identityMat m) m m)) :
    Γ ⊢[PRAAx] neg (matEq (fitting B m) (zeroMat m m) m m) ⋏
      neg (matEq (fitting B m) (identityMat m) m m) :=
  RationalIdempotentBasis.proper_of_same_trace (fitting_idempotent A m)
    (trace_fitting_of_sameTraces hm h) proper

#print axioms trace_fitting_of_sameTraces
#print axioms fitting_proper_of_sameTraces

end RationalMatrixHorner

end LeanProofs.IPRA.Analysis
