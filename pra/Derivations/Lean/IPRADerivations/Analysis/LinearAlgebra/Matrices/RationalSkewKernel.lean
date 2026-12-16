import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSolution

/-! # Factoring through a skew pairing

If W recovers X from PᵀX, skew-symmetry gives X = W(−Xᵀ)P.
Thus X identifies any two columns identified by P. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_comm matNeg matNeg_congr_matEq)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X W U V p r k : PTm n}

theorem transfer_factor (h : Γ ⊢[PRAAx] skew (cross P X p r) r)
    (proj : Γ ⊢[PRAAx] matEq (matMul W (cross P X p r) p r r) X p r) :
    Γ ⊢[PRAAx] matEq X (matMul (matMul W (matNeg (transpose X p r) r p) p r p) P p p r) p r := by
  have neg := matEq_eq_matNeg_of_matAdd_zero (matEq_trans (matAdd_comm _ _ r r) h)
  have rev := matEq_trans neg (matEq_trans (matNeg_congr_matEq (flip P X p r))
    (matEq_symm (matMul_neg_left (transpose X p r) P r p r)))
  exact matEq_trans (matEq_symm proj) (matEq_trans (matMul_congr_right W p r r rev)
    (matEq_symm (matMul_assoc W _ P p r p r)))

theorem transfer_kernel (h : Γ ⊢[PRAAx] skew (cross P X p r) r)
    (proj : Γ ⊢[PRAAx] matEq (matMul W (cross P X p r) p r r) X p r)
    (eq : Γ ⊢[PRAAx] matEq (matMul P U p r k) (matMul P V p r k) p k) :
    Γ ⊢[PRAAx] matEq (matMul X U p r k) (matMul X V p r k) p k := by
  let L := matMul W (matNeg (transpose X p r) r p) p r p
  have read (Z : PTm n) := matEq_trans (matMul_congr_left Z p r k (transfer_factor h proj))
    (matMul_assoc L P Z p p r k)
  exact matEq_trans (read U) (matEq_trans (matMul_congr_right L p p k eq) (matEq_symm (read V)))

#print axioms transfer_factor
#print axioms transfer_kernel

end LeanProofs.IPRA.Analysis.RationalSkew
