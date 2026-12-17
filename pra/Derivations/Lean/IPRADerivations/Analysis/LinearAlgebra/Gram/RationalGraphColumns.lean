import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSection

/-! # Lifting arbitrary columns through a constrained graph

The same linear section works for any number of columns. The second
projection of the lift is the graph action on the given columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockTriangular (matAdd zeroMat matMul_zero_left matMul_zero_right
  matAdd_congr_matEq matAdd_zero_right)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B R K U X L F Z Y b d r w : PTm n}

theorem graph_on_columns
    (graph : Γ ⊢[PRAAx] matEq (matMul U A b b d) (matAdd B (matMul K R b r d) b d) b d)
    (src : Γ ⊢[PRAAx] matEq (matMul A Y b d w) Z b w)
    (ker : Γ ⊢[PRAAx] matEq (matMul R Y r d w) (zeroMat r w) r w) :
    Γ ⊢[PRAAx] matEq (matMul B Y b d w) (matMul U Z b b w) b w := by
  have vanish := matEq_trans (matMul_assoc K R Y b r d w)
    (matEq_trans (matMul_congr_right K b r w ker) (matMul_zero_right b r w K))
  refine matEq_symm (matEq_trans (matMul_congr_right U b b w (matEq_symm src)) ?_)
  refine matEq_trans (matEq_symm (matMul_assoc U A Y b b d w))
    (matEq_trans (matMul_congr_left Y b d w graph) ?_)
  exact matEq_trans (matMul_add_left _ _ Y b d w)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ b w) vanish) (matAdd_zero_right _ b w))

theorem section_columns (Z w : PTm n)
    (ax : Γ ⊢[PRAAx] matEq (matMul A X b d b) F b b)
    (rx : Γ ⊢[PRAAx] matEq (matMul R X r d b) (zeroMat r b) r b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b)
    (graph : Γ ⊢[PRAAx] matEq (matMul U A b b d) (matAdd B (matMul K R b r d) b d) b d) :
    let Y := matMul (matMul X L d b b) Z d b w
    Γ ⊢[PRAAx] matEq (matMul R Y r d w) (zeroMat r w) r w ⋏
      matEq (matMul A Y b d w) Z b w ⋏
      matEq (matMul B Y b d w) (matMul U Z b b w) b w := by
  intro Y
  have sec := graph_section ax rx inv
  have src := matEq_trans (matEq_symm (matMul_assoc A _ Z b d b w))
    (matEq_trans (matMul_congr_left Z b b w sec.andE₁) (matMul_id_left Z b w))
  have ker := matEq_trans (matEq_symm (matMul_assoc R _ Z r d b w))
    (matEq_trans (matMul_congr_left Z r b w sec.andE₂) (matMul_zero_left r b w Z))
  exact .andI ker (.andI src (graph_on_columns graph src ker))

#print axioms graph_on_columns
#print axioms section_columns

end LeanProofs.IPRA.Analysis.RationalMetricGraph
