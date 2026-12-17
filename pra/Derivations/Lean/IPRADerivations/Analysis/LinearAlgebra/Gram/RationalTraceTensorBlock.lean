import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorLine
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorAlgebra

/-! # Restrict a regular operator to the unit line of a tensor factor -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open RationalCyclicAction (commutes)
open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep isCommRatAlg inRegAlg algCoords blockMetric
  regRep_congr_matEq isRatAlg_leftUnit inRegAlg_regRep inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a b L P h k : PTm n}

theorem block_commutes (Y D h k : PTm n) :
    Γ ⊢[PRAAx] commutes (blockMetric Y h k) (matKron D (identityMat k) h h k k) (h*k) := by
  refine matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matEq_trans ?_ (matEq_symm (matMul_matKron _ _ _ _ _ _ _ _ _ _)))
  exact matKron_congr_matEq (matEq_trans (matMul_id_left _ _ _) (matEq_symm (matMul_id_right _ _ _)))
    (RationalCyclicAction.commute_id _ _)

theorem right_action (F y : PTm n) (s : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] matEq (regRep (tensorBasis E F h k) (h*k) (simpleTensor a y h k))
      (blockMetric (regRep F k y) h k) (h*k) (h*k) :=
  matEq_trans (tensor_action _ _ _ _ pos)
    (matKron_congr_matEq (isRatAlg_leftUnit s.andE₁) (matEq_refl _ _ _))

theorem right_regular (y : PTm n) (s : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (t : Γ ⊢[PRAAx] isCommRatAlg F b k) (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k)
      (blockMetric (regRep F k y) h k) :=
  inRegAlg_congr_matEq (right_action F y s pos)
    (inRegAlg_regRep _ _ _ _ (tensor_algebra s.andE₁ t.andE₁ pos))

theorem restrict_block (s : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one (h*k))
    (inv : Γ ⊢[PRAAx] matEq (matMul L a one h one) (identityMat one) one one)
    (reg : Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) P)
    (comm : Γ ⊢[PRAAx] commutes P (lineMap a L h k) (h*k)) :
    let v := algCoords P (simpleTensor a b h k) (h*k)
    Γ ⊢[PRAAx] matEq P (blockMetric (regRep F k (readLine L v h k)) h k) (h*k) (h*k) := by
  intro v
  let u := simpleTensor a b h k
  let D := lineMap a L h k
  have fixed : Γ ⊢[PRAAx] matEq v (matMul D v (h*k) (h*k) one) (h*k) one :=
    matEq_trans (matMul_congr_right P _ _ _ (matEq_symm (line_fix b k inv pos)))
      (matEq_trans (matEq_symm (matMul_assoc P D u _ _ _ _))
        (matEq_trans (matMul_congr_left u _ _ _ comm) (matMul_assoc D P u _ _ _ _)))
  exact matEq_trans reg (matEq_trans (regRep_congr_matEq (matEq_trans fixed (line_action a L v pos)))
    (right_action F _ s pos))

#print axioms block_commutes
#print axioms right_regular
#print axioms restrict_block

end LeanProofs.IPRA.Analysis.RationalMetricGraph
