import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphChange

/-! # Pulling a split pairing back along an isometry

A change of the left frame multiplies the pairing by the transposed
transition. Changing both frames therefore preserves the ambient
form whenever the transition is an isometry. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matMul_sub_right metricGram)
open RationalMetricPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C G K p h d r A B m : PTm n}

private theorem on_left (D : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul A K m d d) B m d) :
    Γ ⊢[PRAAx] matEq (matMul (transpose B m d) D d m d)
      (matMul (transpose K d d) (matMul (transpose A m d) D d m d) d d d) d d := by
  have adj := matEq_trans (transpose_congr_matEq (matEq_symm eq)) (transpose_matMul A K m d d)
  exact matEq_trans (matMul_congr_left D d m d adj) (matMul_assoc _ _ D d d m d)

private theorem pairing_left (H Y : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul A K m d d) B m d) :
    Γ ⊢[PRAAx] matEq (pairing H B Y m d)
      (matMul (transpose K d d) (pairing H A Y m d) d d d) d d :=
  matEq_trans (matMul_assoc _ H Y d m m d) (matEq_trans (on_left _ eq)
    (matMul_congr_right _ d d d (matEq_symm (matMul_assoc _ H Y d m m d))))

theorem change_left (x y z : Coordinates n)
    (hx : Γ ⊢[PRAAx] x.split y J C G p h d r)
    (map : Γ ⊢[PRAAx] x.change z K p h d r) :
    Γ ⊢[PRAAx] z.split y J C (matMul (transpose K d d) G d d d) p h d r := by
  unfold change at map
  ipra_rcases map as ⟨pos,negPart,con,dual⟩
  let T := transpose K d d
  have cross := matEq_trans (matAdd_congr_matEq (on_left y.dual con) (on_left y.constraint dual))
    (matEq_symm (matMul_add_right T _ _ d d d))
  refine matEq_trans (matSub_congr_matEq (pairing_left J y.pos pos) (pairing_left C y.negPart negPart)) ?_
  refine matEq_trans (matEq_symm (matMul_sub_right T _ _ d d d)) ?_
  exact matEq_trans (matMul_congr_right T d d d hx)
    (matEq_trans (matMul_add_right T G _ d d d)
      (matAdd_congr_matEq (matEq_refl _ d d) (matEq_symm cross)))

theorem split_isometry (x z : Coordinates n)
    (hx : Γ ⊢[PRAAx] x.split x J C G p h d r)
    (map : Γ ⊢[PRAAx] x.change z K p h d r)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G K d d) G d d) :
    Γ ⊢[PRAAx] z.split z J C G p h d r :=
  matEq_trans (change_right z x z (change_left x x z hx map) map)
    (matAdd_congr_matEq iso (matEq_refl _ d d))

#print axioms change_left
#print axioms split_isometry

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
