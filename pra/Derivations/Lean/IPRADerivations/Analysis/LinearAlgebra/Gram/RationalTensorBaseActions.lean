import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCompressedRegular
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBlockPrime
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorReading

/-! # Lifting the action of either tensor factor

A row and a column acting on one factor intertwine every basis multiplication
on the other factor. They need not be inverse to each other. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockRank (blockMetric_one)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matMul_matKron)
open RationalMatrixAlgebra
open RationalMatrixValuation (liftsBasis hasActionLift_of_lift subst_hasActionLift leftTensor)
open RationalSplitColumn (readRow_tensor tensor_product)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a F b h k : PTm n}

/-- The rectangular version of `block_commutes`. -/
theorem block_intertwine (B P u v k : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (blockMetric B u k) (matKron P (identityMat k) u v k k) (u*k) (u*k) (v*k))
      (matMul (matKron P (identityMat k) u v k k) (blockMetric B v k) (u*k) (v*k) (v*k))
      (u*k) (v*k) :=
  matEq_trans (matEq_trans (matMul_matKron (identityMat u) B P (identityMat k) u u v k k k)
    (matKron_congr_matEq (matMul_id_left P u v) (matMul_id_right B k k)))
    (matEq_symm (matEq_trans (matMul_matKron P (identityMat k) (identityMat v) B u v v k k k)
      (matKron_congr_matEq (matMul_id_right P u v) (matMul_id_left B k k))))

theorem right_base_actions (P J B h k : PTm n) :
    let U := matKron P (identityMat k) one h k k
    let V := matKron J (identityMat k) h one k k
    let R := blockMetric B h k
    Γ ⊢[PRAAx] matEq (matMul U R k (h*k) (h*k)) (matMul B U k k (h*k)) k (h*k) ⋏
      matEq (matMul R V (h*k) (h*k) k) (matMul V B (h*k) k k) (h*k) k := by
  intro U V R
  have row := block_intertwine (Γ := Γ) B P one h k
  have col := block_intertwine (Γ := Γ) B J h one k
  ipra_rw [one_mul k] at row using [subst_matEq,subst_matMul]
  ipra_rw [one_mul k] at col using [subst_matEq,subst_matMul]
  exact .andI (matEq_trans (matEq_symm row) (matMul_congr_left U k k (h*k) (blockMetric_one B k)))
    (matEq_trans col (matMul_congr_right V (h*k) k k (blockMetric_one B k)))

theorem lifts_right_factor (P J : PTm n) (s : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (t : Γ ⊢[PRAAx] isCommRatAlg F b k) (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] liftsBasis (tensorBasis E F h k) (simpleTensor a b h k) F
      (matKron P (identityMat k) one h k k) (matKron J (identityMat k) h one k k) (h*k) k := by
  unfold liftsBasis
  ipra_enter [hi] with [s,t,pos] using [subst_isCommRatAlg,subst_hasActionLift,subst_entry,
    subst_tensorBasis,subst_simpleTensor,subst_matKron,subst_identityMat]
  ipra_scope i sh _
  let B := entry (sh F) i
  refine hasActionLift_of_lift (R := blockMetric B (sh h) (sh k)) ?_
  exact .andI (block_regular s t pos (regular_entry t.andE₁ hi))
    (right_base_actions (sh P) (sh J) B (sh h) (sh k))

theorem lifts_left_factor (P J : PTm n) (s : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (t : Γ ⊢[PRAAx] isCommRatAlg F b k) (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] liftsBasis (tensorBasis E F h k) (simpleTensor a b h k) E
      (matKron (identityMat h) P h h one k) (matKron (identityMat h) J h h k one) (h*k) h := by
  unfold liftsBasis
  ipra_enter [hi] with [s,t,pos] using [subst_isCommRatAlg,subst_hasActionLift,subst_entry,
    subst_tensorBasis,subst_simpleTensor,subst_matKron,subst_identityMat]
  ipra_scope i sh _
  let B := entry (sh E) i
  refine hasActionLift_of_lift (R := leftTensor B (sh h) (sh k)) ?_
  exact .andI (left_regular s t pos (regular_entry s.andE₁ hi))
    (.andI (readRow_tensor B (sh h) (sh h) (sh k) (sh P))
      (tensor_product B (sh h) (sh h) (sh k) (sh J)))

#print axioms block_intertwine
#print axioms right_base_actions
#print axioms lifts_right_factor
#print axioms lifts_left_factor

end LeanProofs.IPRA.Analysis.RationalMetricGraph
