import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect

/-! # Changing the right frame in an indefinite pairing

Composing all four coordinate maps with the same transition
produces the mixed pairing from the original decomposition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matMul_sub_left)
open RationalMetricPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C G K p h d r A B m : PTm n}

def change (x y : Coordinates n) (K p h d r : PTm n) :=
  matEq (matMul x.pos K p d d) y.pos p d ⋏
  matEq (matMul x.negPart K h d d) y.negPart h d ⋏
  matEq (matMul x.constraint K r d d) y.constraint r d ⋏
  matEq (matMul x.dual K r d d) y.dual r d

private theorem on_right (D : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul A K m d d) B m d) :
    Γ ⊢[PRAAx] matEq (matMul D B d m d) (matMul (matMul D A d m d) K d d d) d d :=
  matEq_trans (matMul_congr_right D d m d (matEq_symm eq)) (matEq_symm (matMul_assoc D A K d m d d))

theorem change_right (x y z : Coordinates n)
    (split : Γ ⊢[PRAAx] x.split y J C G p h d r)
    (map : Γ ⊢[PRAAx] y.change z K p h d r) :
    Γ ⊢[PRAAx] x.split z J C (matMul G K d d d) p h d r := by
  unfold change at map
  ipra_rcases map as ⟨pos,negPart,con,dual⟩
  have cross := matEq_trans (matAdd_congr_matEq (on_right (transpose x.constraint r d) dual)
      (on_right (transpose x.dual r d) con)) (matEq_symm (matMul_add_left _ _ K d d d))
  refine matEq_trans (matSub_congr_matEq (on_right _ pos) (on_right _ negPart)) ?_
  refine matEq_trans (matEq_symm (matMul_sub_left _ _ K d d d)) ?_
  exact matEq_trans (matMul_congr_left K d d d split)
    (matEq_trans (matMul_add_left G _ K d d d)
      (matAdd_congr_matEq (matEq_refl _ d d) (matEq_symm cross)))

#print axioms change_right

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
