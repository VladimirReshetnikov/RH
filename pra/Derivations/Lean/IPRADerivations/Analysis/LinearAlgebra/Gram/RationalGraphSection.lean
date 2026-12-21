import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Reading a graph through a section in the constraint kernel

Normalizing X by the inverse of its image gives a section Y of A.
Any such section reads U directly from B because R Y vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockTriangular (matAdd zeroMat matMul_zero_left matMul_zero_right
  matAdd_congr_matEq matAdd_zero_right)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A X F R L U B K Y b d r : PTm n}

theorem graph_section
    (ax : Γ ⊢[PRAAx] matEq (matMul A X b d b) F b b)
    (rx : Γ ⊢[PRAAx] matEq (matMul R X r d b) (zeroMat r b) r b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b) :
    let Y := matMul X L d b b
    Γ ⊢[PRAAx] matEq (matMul A Y b d b) (identityMat b) b b ⋏
      matEq (matMul R Y r d b) (zeroMat r b) r b := by
  intro Y
  refine .andI (matEq_trans (matEq_symm (matMul_assoc A X L b d b b)) ?_)
    (matEq_trans (matEq_symm (matMul_assoc R X L r d b b)) ?_)
  · exact matEq_trans (matMul_congr_left L b b b ax) (right_of_equal_width (.eqRefl b) inv)
  · exact matEq_trans (matMul_congr_left L r b b rx) (matMul_zero_left r b b L)

theorem read_graph
    (graph : Γ ⊢[PRAAx] matEq (matMul U A b b d) (matAdd B (matMul K R b r d) b d) b d)
    (sec : Γ ⊢[PRAAx] matEq (matMul A Y b d b) (identityMat b) b b)
    (ker : Γ ⊢[PRAAx] matEq (matMul R Y r d b) (zeroMat r b) r b) :
    Γ ⊢[PRAAx] matEq U (matMul B Y b d b) b b := by
  have recover := matEq_trans (matMul_assoc U A Y b b d b)
    (matEq_trans (matMul_congr_right U b b b sec) (matMul_id_right U b b))
  have vanish := matEq_trans (matMul_assoc K R Y b r d b)
    (matEq_trans (matMul_congr_right K b r b ker) (matMul_zero_right b r b K))
  refine matEq_trans (matEq_symm recover) (matEq_trans (matMul_congr_left Y b d b graph) ?_)
  exact matEq_trans (matMul_add_left _ _ Y b d b)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ b b) vanish) (matAdd_zero_right _ b b))

#print axioms graph_section
#print axioms read_graph

end LeanProofs.IPRA.Analysis.RationalMetricGraph
