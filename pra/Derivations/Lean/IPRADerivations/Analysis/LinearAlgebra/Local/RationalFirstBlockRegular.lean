import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFirstBlockInclusion

/-! # Regular actions on the first block and projection to it -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalFirstBlock
open RationalMatrixAlgebra
open RationalKroneckerProduct (matKron)
open RationalStarAlgebraTraceForm (regRep)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E F d h n X Y : PTm k}

theorem first_block_unit (hn : Γ ⊢[PRAAx] le one n) (dim : Γ ⊢[PRAAx] d ≐ n * h)
    (unit : Γ ⊢[PRAAx] matEq (matMul (inclusion n h) Y d h one) X d one) :
    Γ ⊢[PRAAx] matEq (matMul (projection n h) X h d one) Y h one := by
  exact ipra_chain matEq_trans [matEq_symm (matMul_replace_right (projection n h) h unit),
    matMul_congr_left Y h h one (projection_inclusion hn dim),matMul_id_left Y h one]

theorem first_block_lift (dim : Γ ⊢[PRAAx] d ≐ n * h)
    (table : Γ ⊢[PRAAx] matEq (regRep E d (matMul (inclusion n h) Y d h one))
      (matKron (identityMat n) (regRep F h Y) n n h h) d d) :
    Γ ⊢[PRAAx] matEq
      (matMul (regRep E d (matMul (inclusion n h) Y d h one)) (inclusion n h) d d h)
      (matMul (inclusion n h) (regRep F h Y) d h h) d h :=
  matEq_trans (matMul_congr_left (inclusion n h) d d h table)
    (inclusion_action (regRep F h Y) dim)

theorem first_block_project (dim : Γ ⊢[PRAAx] d ≐ n * h)
    (repeated : Γ ⊢[PRAAx] matEq (regRep E d X)
      (matKron (identityMat n) (regRep F h (matMul (projection n h) X h d one)) n n h h) d d) :
    Γ ⊢[PRAAx] matEq
      (matMul (regRep F h (matMul (projection n h) X h d one)) (projection n h) h h d)
      (matMul (projection n h) (regRep E d X) h d d) h d :=
  matEq_trans (projection_action _ dim)
    (matMul_congr_right (projection n h) h d d (matEq_symm repeated))

#print axioms first_block_unit
#print axioms first_block_lift
#print axioms first_block_project

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
