import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry

/-! # Transport of a self-adjoint action by an involution

For Z = C (X C), the relation C Z = X C gives Zᵀ Cᵀ = Cᵀ Xᵀ.
This transfers the action of X to the pairing Cᵀ H. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {C X H h : PTm n}

theorem frobenius_action (inv : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h)
    (act : Γ ⊢[PRAAx] matEq (matMul H X h h h) (matMul (transpose X h h) H h h h) h h) :
    let R := matMul (transpose C h h) H h h h
    let Z := matMul C (matMul X C h h h) h h h
    Γ ⊢[PRAAx] matEq (matMul R X h h h) (matMul (transpose Z h h) R h h h) h h := by
  intro R Z
  let Y := matMul X C h h h
  have cancel := matEq_trans (matEq_symm (matMul_assoc C C Y h h h h))
    (matEq_trans (matMul_congr_left Y h h h inv) (matMul_id_left Y h h))
  have adj := matEq_trans (matEq_symm (transpose_matMul C Z h h h))
    (matEq_trans (transpose_congr_matEq cancel) (transpose_matMul X C h h h))
  refine matEq_trans (matMul_assoc (transpose C h h) H X h h h h)
    (matEq_trans (matMul_congr_right _ h h h act) ?_)
  refine matEq_trans (matEq_symm (matMul_assoc _ _ H h h h h)) ?_
  exact matEq_trans (matMul_congr_left H h h h (matEq_symm adj)) (matMul_assoc _ _ H h h h h)

#print axioms frobenius_action

end LeanProofs.IPRA.Analysis.RationalMetricGraph
