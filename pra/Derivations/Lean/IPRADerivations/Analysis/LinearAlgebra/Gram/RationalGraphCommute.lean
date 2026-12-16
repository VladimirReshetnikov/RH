import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSection

/-! # Commutation of the induced map with an action on the graph

The relation R D = T R lets us read U C from the same section as U,
with B replaced by B D and the correction K replaced by K T. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockTriangular (matAdd zeroMat matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A U B K R Y C D T b d r : PTm n}

theorem graph_commute
    (graph : Γ ⊢[PRAAx] matEq (matMul U A b b d) (matAdd B (matMul K R b r d) b d) b d)
    (sec : Γ ⊢[PRAAx] matEq (matMul A Y b d b) (identityMat b) b b)
    (ker : Γ ⊢[PRAAx] matEq (matMul R Y r d b) (zeroMat r b) r b)
    (ca : Γ ⊢[PRAAx] matEq (matMul A D b d d) (matMul C A b b d) b d)
    (cb : Γ ⊢[PRAAx] matEq (matMul B D b d d) (matMul C B b b d) b d)
    (cr : Γ ⊢[PRAAx] matEq (matMul R D r d d) (matMul T R r r d) r d) :
    Γ ⊢[PRAAx] matEq (matMul U C b b b) (matMul C U b b b) b b := by
  have left := matEq_trans (matMul_assoc U C A b b b d)
    (matEq_trans (matMul_congr_right U b b d (matEq_symm ca)) (matEq_symm (matMul_assoc U A D b b d d)))
  have correction := matEq_trans (matMul_assoc K R D b r d d)
    (matEq_trans (matMul_congr_right K b r d cr) (matEq_symm (matMul_assoc K T R b r r d)))
  have action := matEq_trans left (matEq_trans (matMul_congr_left D b d d graph)
    (matEq_trans (matMul_add_left _ _ D b d d) (matAdd_congr_matEq cb correction)))
  exact matEq_trans (read_graph action sec ker) (matEq_trans (matMul_assoc C B Y b b d b)
    (matMul_congr_right C b b b (matEq_symm (read_graph graph sec ker))))

#print axioms graph_commute

end LeanProofs.IPRA.Analysis.RationalMetricGraph
