import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDualColumns

/-! # An integral left inverse for the signed standard columns -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (subst_subMat)
open RationalBlockPartitions (bot lower)
open RationalBlockTriangular (zeroMat matNeg subst_matNeg matNeg_congr_matEq)
open RationalIntegralBlocks (integerRect integer_identity integer_zero integer_hcat integer_mul integer_neg
  subst_integerRect)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open private matNeg_neg from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h r d : PTm n}

def standardReader (p h r : PTm n) :=
  matNeg (matMul (lower r r) (lower (p+h) (r+r)) r (r+r) (p+h+(r+r))) r (p+h+(r+r))

theorem standard_section (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    let G := standardReader p h r
    Γ ⊢[PRAAx] integerRect G r d ⋏ matEq (matMul G (standardColumns p h r d) r d r)
      (identityMat r) r r := by
  dsimp only [standardColumns]
  ipra_rw [dim] using [subst_integerRect,subst_matEq,subst_matMul,subst_matNeg,subst_subMat]
  let b := p+h
  let D := b+(r+r)
  let U := standardColumns p h r D
  have il (a c : PTm n) : Γ ⊢[PRAAx] integerRect (lower a c) c (a+c) :=
    integer_hcat (integer_zero c a) (integer_identity c)
  have cols := matEq_trans (matEq_symm (matMul_id_right (Γ := Γ) U D r))
    (standard_product (identityMat r) p h r r)
  have first := matEq_trans (matMul_congr_right (lower b (r+r)) _ _ _ cols) (bot _ _ b (r+r) r)
  have last := matEq_trans (matMul_assoc (lower r r) (lower b (r+r)) U r (r+r) D r)
    (matEq_trans (matMul_congr_right _ _ _ _ first) (bot _ _ r r r))
  exact .andI (integer_neg (integer_mul (il r r) (il b (r+r))))
    (matEq_trans (matMul_neg_left _ _ r D r)
      (matEq_trans (matNeg_congr_matEq last) (matNeg_neg _ _ _)))

#print axioms standard_section

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
