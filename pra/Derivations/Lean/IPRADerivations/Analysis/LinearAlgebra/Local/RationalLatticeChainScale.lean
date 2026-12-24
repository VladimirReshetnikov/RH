import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeChain
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence

/-! # Natural scaling through a chain of bases

The two dilation factors multiply under composition. A full-rank
change of basis also reflects dilation of columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixValuation (nat_scale_mul)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d X Y m : PTm n}

theorem scaled_chain (C m G B d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode C) G d d)
      (scaleMat (natCode m) B d d) d d d)
      (scaleMat (natCode (C*m)) (matMul G B d d d) d d) d d :=
  ipra_chain matEq_trans [
    scaleMat_mul_right (natCode C) G (scaleMat (natCode m) B d d) d d d,
    scaleMat_congr_matEq (rationalEq_refl (natCode C)) (scaleMat_mul_left (natCode m) G B d d d),
    nat_scale_mul C m (matMul G B d d d) d d]

theorem cancel_chain_scale (pg : Γ ⊢[PRAAx] le one (weight G d))
    (eq : Γ ⊢[PRAAx] matEq (matMul G X d d one)
      (scaleMat (natCode m) (matMul G Y d d one) d one) d one) :
    Γ ⊢[PRAAx] matEq X (scaleMat (natCode m) Y d one) d one :=
  cancel_left pg (matEq_trans eq (matEq_symm (scaleMat_mul_left (natCode m) G Y d d one)))

#print axioms scaled_chain
#print axioms cancel_chain_scale

end LeanProofs.IPRA.Analysis.RationalCosetCode
