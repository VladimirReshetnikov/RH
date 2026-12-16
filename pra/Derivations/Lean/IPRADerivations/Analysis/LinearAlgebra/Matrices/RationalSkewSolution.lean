import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # An alternating correction for a rectangular matrix equation

For U = X A and V = P A, take B = Dᵀ U and C = Vᵀ U.
The correction B − (Bᵀ + C) is skew when Pᵀ X is skew. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left
  transpose_matSub transpose_matAdd matSub_zero_right)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P X A D K B C p r : PTm n}

def skew (C p : PTm n) := matEq (matAdd (transpose C p p) C p p) (zeroMat p p) p p

def adjust (B C p : PTm n) := matSub B (matAdd (transpose B p p) C p p) p p

def cross (P X p r : PTm n) := matMul (transpose P p r) X r p r

def solution (P X A D p r : PTm n) :=
  let U := matMul X A p r p
  adjust (matMul (transpose D p p) U p p p) (cross (matMul P A p r p) U p p) p

ipra_subst skew [subst_matEq,subst_matAdd,subst_transpose,subst_zeroMat]
ipra_subst adjust [subst_matSub,subst_matAdd,subst_transpose]
ipra_subst cross [subst_matMul,subst_transpose]
ipra_subst solution [subst_adjust,subst_matMul,subst_transpose,subst_cross]

theorem flip (P X p r : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (cross P X p r) r r) (cross X P p r) r r :=
  matEq_trans (transpose_matMul _ X r p r)
    (matMul_congr_right _ r p r (transpose_transpose P p r))

#print axioms flip

end LeanProofs.IPRA.Analysis.RationalSkew
