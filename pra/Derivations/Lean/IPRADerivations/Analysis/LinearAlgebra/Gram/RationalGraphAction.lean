import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnShear
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Applying a graph relation to lifted columns

When both the target and constraint images have a common right factor,
the graph image has that factor too. A zero block in the constraint
leaves the corresponding target columns unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (matAdd matNeg zeroMat matMul_zero_right matEq_hcatMat
  matAdd_congr_matEq matAdd_zero_right)
open RationalColumnShear (add_hcat)
open RationalMatrixDistributivity (matMul_add_left)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U A B K R X Y P Q M Z b d r q p h : PTm n}

theorem graph_action
    (graph : Γ ⊢[PRAAx] matEq (matMul U A b b d) (matAdd B (matMul K R b r d) b d) b d)
    (src : Γ ⊢[PRAAx] matEq (matMul A X b d q) Y b q)
    (tgt : Γ ⊢[PRAAx] matEq (matMul B X b d q) (matMul P M b q q) b q)
    (lift : Γ ⊢[PRAAx] matEq (matMul R X r d q) (matMul Q M r q q) r q) :
    Γ ⊢[PRAAx] matEq (matMul U Y b b q) (matMul (matAdd P (matMul K Q b r q) b q) M b q q) b q := by
  have correction := matEq_trans (matMul_assoc K R X b r d q)
    (matEq_trans (matMul_congr_right K b r q lift) (matEq_symm (matMul_assoc K Q M b r q q)))
  refine matEq_trans (matMul_congr_right U b b q (matEq_symm src))
    (matEq_trans (matEq_symm (matMul_assoc U A X b b d q)) ?_)
  refine matEq_trans (matMul_congr_left X b d q graph) (matEq_trans (matMul_add_left _ _ X b d q) ?_)
  exact matEq_trans (matAdd_congr_matEq tgt correction) (matEq_symm (matMul_add_left _ _ M b q q))

theorem graph_action_tail
    (graph : Γ ⊢[PRAAx] matEq (matMul U A b b d) (matAdd B (matMul K R b r d) b d) b d)
    (src : Γ ⊢[PRAAx] matEq (matMul A X b d (p+h)) Y b (p+h))
    (tgt : Γ ⊢[PRAAx] matEq (matMul B X b d (p+h))
      (matMul (hcatMat P (matNeg Z b h) b p h) M b (p+h) (p+h)) b (p+h))
    (lift : Γ ⊢[PRAAx] matEq (matMul R X r d (p+h))
      (matMul (hcatMat Q (zeroMat r h) r p h) M r (p+h) (p+h)) r (p+h)) :
    Γ ⊢[PRAAx] matEq (matMul U Y b b (p+h))
      (matMul (hcatMat (matAdd P (matMul K Q b r p) b p) (matNeg Z b h) b p h)
        M b (p+h) (p+h)) b (p+h) := by
  have correction := matEq_trans (matMul_hcat_right (Γ := Γ) K Q (zeroMat r h) b r p h)
    (matEq_hcatMat (matEq_refl _ b p) (matMul_zero_right b r h K))
  refine matEq_trans (graph_action graph src tgt lift) (matMul_congr_left M b (p+h) (p+h) ?_)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ b (p+h)) correction)
    (matEq_trans (add_hcat _ _ _ _ b p h) ?_)
  exact matEq_hcatMat (matEq_refl _ b p) (matAdd_zero_right _ b h)

#print axioms graph_action
#print axioms graph_action_tail

end LeanProofs.IPRA.Analysis.RationalMetricGraph
