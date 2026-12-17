import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceImages

/-! # The signed standard columns cancel the final hyperbolic coordinate -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (vcatMat subMat)
open RationalBlockPartitions (top bot upper lower split_rows)
open RationalBlockTriangular (zeroMat matNeg matAdd matMul_zero_left matMul_zero_right
  matMul_vcat_left matEq_vcatMat matMul_hcat_vcat matAdd_congr_matEq matAdd_zero_right matAdd_neg_cancel)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalLocalJacobi (vcatMat_zeroMat matAdd_vcatMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {r p h m X : PTm n}

private theorem first_product (A Y d r h m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (subMat A zero zero d r) Y d r m)
      (matMul A (vcatMat Y (zeroMat h m) r h m) d (r+h) m) d m := by
  refine matEq_symm (matEq_trans (matMul_congr_left _ _ _ _ (matEq_hcat_subMat A d r h)) ?_)
  exact matEq_trans (matMul_hcat_vcat _ _ _ _ d r h m)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ d m) (matMul_zero_right _ _ _ _))
      (matAdd_zero_right _ d m))

theorem standard_product (Y p h r m : PTm n) :
    let b := p+h
    let d := b+(r+r)
    Γ ⊢[PRAAx] matEq (matMul (standardColumns p h r d) Y d r m)
      (vcatMat (zeroMat b m) (vcatMat (zeroMat r m) (matNeg Y r m) r r m) b (r+r) m) d m := by
  intro b d
  let A := subMat (inclusions p h r) zero zero d r
  let V := matNeg Y r m
  let Z := vcatMat V (zeroMat h m) r h m
  refine matEq_trans (matMul_neg_left A Y d r m)
    (matEq_trans (matEq_symm (matMul_neg_right A Y d r m)) ?_)
  refine matEq_trans (first_product (inclusions p h r) V d r h m)
    (matEq_trans (matMul_vcat_left _ _ Z b (r+r) (r+h) m) (matEq_vcatMat ?_ ?_))
  · exact matEq_trans (matMul_vcat_left _ _ Z p h (r+h) m)
      (matEq_trans (matEq_vcatMat (matMul_zero_left _ _ _ _) (bot _ _ r h m)) (vcatMat_zeroMat p h m))
  exact matEq_trans (matMul_vcat_left _ _ Z r r (r+h) m)
    (matEq_vcatMat (matMul_zero_left _ _ _ _) (top _ _ r h m))

theorem cancel_dual (p h : PTm n)
    (hz : Γ ⊢[PRAAx] matEq (matMul (upper r r) (matMul (lower (p+h) (r+r)) X
      (r+r) (p+h+(r+r)) m) r (r+r) m) (zeroMat r m) r m) :
    let b := p+h
    let d := b+(r+r)
    let Y := matMul (lower r r) (matMul (lower b (r+r)) X (r+r) d m) r (r+r) m
    Γ ⊢[PRAAx] matEq (matAdd X (matMul (standardColumns p h r d) Y d r m) d m)
      (vcatMat (matMul (upper b (r+r)) X b d m) (zeroMat (r+r) m) b (r+r) m) d m := by
  intro b d Y
  let Z := matMul (lower b (r+r)) X (r+r) d m
  have part := matEq_trans (split_rows (Γ := Γ) Z r r m) (matEq_vcatMat hz (matEq_refl Y r m))
  refine matEq_trans (matAdd_congr_matEq (split_rows X b (r+r) m) (standard_product Y p h r m)) ?_
  refine matEq_trans (matAdd_vcatMat _ _ _ _ b (r+r) m)
    (matEq_vcatMat (matAdd_zero_right _ b m) ?_)
  refine matEq_trans (matAdd_congr_matEq part (matEq_refl _ _ _)) ?_
  exact matEq_trans (matAdd_vcatMat _ _ _ _ r r m)
    (matEq_trans (matEq_vcatMat (matAdd_zero_right _ _ _) (matAdd_neg_cancel Y r m))
      (vcatMat_zeroMat r r m))

#print axioms standard_product
#print axioms cancel_dual

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
