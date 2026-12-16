import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiProduct

/-! # Recovering kernel columns from the first block of coordinates

If D kills W and V and is injective on the columns of X, any
representation of V in [W, X] has vanishing X coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matMul_zero_right matAdd_comm
  matAdd_congr_matEq matAdd_zero_right)
open RationalJacobiProduct (project)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W X T V D L b p q k a : PTm n}

theorem kernel_head
    (src : Γ ⊢[PRAAx] matEq (matMul (hcatMat W X b p q) T b (p+q) k) V b k)
    (dw : Γ ⊢[PRAAx] matEq (matMul D W a b p) (zeroMat a p) a p)
    (dv : Γ ⊢[PRAAx] matEq (matMul D V a b k) (zeroMat a k) a k)
    (inv : Γ ⊢[PRAAx] matEq (matMul L (matMul D X a b q) q a q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul W (subMat T zero zero p k) b p k) V b k := by
  let A := subMat T zero zero p k
  let B := subMat T p zero q k
  have split := matEq_trans (matEq_symm src)
    (matEq_trans (matMul_congr_right _ b (p+q) k (matEq_vcat_subMat T p q k))
      (matMul_hcat_vcat W X A B b p q k))
  have proj := project D X W V B A a b k p q dw (matEq_trans split (matAdd_comm _ _ b k))
  have vanish : Γ ⊢[PRAAx] matEq B (zeroMat q k) q k := by
    refine matEq_trans (matEq_symm (matMul_id_left B q k)) ?_
    refine matEq_trans (matMul_congr_left B q q k (matEq_symm inv)) ?_
    refine matEq_trans (matMul_assoc L _ B q a q k) ?_
    exact matEq_trans (matMul_congr_right L q a k (matEq_trans (matEq_symm proj) dv))
      (matMul_zero_right q a k L)
  have drop := matEq_trans (matMul_congr_right X b q k vanish) (matMul_zero_right b q k X)
  exact matEq_symm (matEq_trans split (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ b k) drop) (matAdd_zero_right _ b k)))

#print axioms kernel_head

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
