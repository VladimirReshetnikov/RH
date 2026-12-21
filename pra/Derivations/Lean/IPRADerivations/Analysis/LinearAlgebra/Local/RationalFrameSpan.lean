import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Restriction of a frame decomposition to a kernel

The correction through F vanishes on the columns of Y.
The coefficients L of Y in J therefore give coefficients W L of R Y in B. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFrameTransport

open_ipra
open RationalBlockTriangular (matAdd zeroMat matMul_zero_right matAdd_congr_matEq matAdd_zero_right)
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J W K F B R L Y d s u b p : PTm n}

theorem in_frame (jl : Γ ⊢[PRAAx] matEq (matMul J L d s p) Y d p)
    (fy : Γ ⊢[PRAAx] matEq (matMul F Y b d p) (zeroMat b p) b p)
    (rj : Γ ⊢[PRAAx] matEq (matMul R J d d s)
      (matAdd (matMul B W d u s) (matMul K (matMul F J b d s) d b s) d s) d s) :
    Γ ⊢[PRAAx] matEq (matMul R Y d d p) (matMul B (matMul W L u s p) d u p) d p := by
  have zero := matEq_trans (matMul_assoc F J L b d s p)
    (matEq_trans (matMul_congr_right F b d p jl) fy)
  have vanish := matEq_trans (matMul_assoc K _ L d b s p)
    (matEq_trans (matMul_congr_right K d b p zero) (matMul_zero_right d b p K))
  refine matEq_trans (matMul_congr_right R d d p (matEq_symm jl)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc R J L d d s p)) ?_
  refine matEq_trans (matMul_congr_left L d s p rj) ?_
  exact matEq_trans (matMul_add_left _ _ L d s p)
    (matEq_trans (matAdd_congr_matEq (matMul_assoc B W L d u s p) vanish) (matAdd_zero_right _ d p))

#print axioms in_frame

end LeanProofs.IPRA.Analysis.RationalFrameTransport
