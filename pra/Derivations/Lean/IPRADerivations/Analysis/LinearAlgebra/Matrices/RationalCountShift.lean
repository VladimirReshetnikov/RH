import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountAverage

/-! # Normalizing a matrix of incidence counts

The diagonal contribution gives the identity matrix. Divide the
second factor of the product by the common multiplicity d, then
write the remaining counts C as c times their average C/c. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matAdd matAdd_at matAdd_congr_matEq)
open RationalDivision (reciprocal)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_reciprocal
  matEq_scaleMat_reciprocal)
open RationalNaturalScaling (nat_nonzero)
open RationalSignedInteger (natCode natCode_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C T U m i j a c d : PTm n}

theorem natural_shift_cell (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hc : Γ ⊢[PRAAx] cell C i j ≐ natCode a)
    (he : Γ ⊢[PRAAx] cell A i j ≐ natCode (d * (eqb i j + a))) :
    Γ ⊢[PRAAx] rationalEq (cell A i j)
      (cell (scaleMat (natCode d) (matAdd (identityMat m) C m m) m m) i j) := by
  have e := (matAdd_at (identityMat m) C m m i j hi hj).eqTrans
    ((add_congr (identityMat_eqb hi hj) hc).eqTrans (natCode_add _ _))
  exact count_scale_cell hi hj e he

theorem normalize_count_shift (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le one c)
    (raw : Γ ⊢[PRAAx] matEq (matMul T U m m m)
      (scaleMat (natCode d) (matAdd (identityMat m) C m m) m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul T (scaleMat (reciprocal (natCode d)) U m m) m m m)
      (matAdd (identityMat m) (scaleMat (natCode c) (scaleMat (reciprocal (natCode c)) C m m) m m)
        m m) m m :=
  ipra_chain matEq_trans with matEq_symm [
    scaleMat_mul_left _ _ _ _ _ _,
    ← matEq_scaleMat_reciprocal (nat_nonzero d hd) (matEq_symm raw),
    matAdd_congr_matEq (matEq_refl (identityMat m) m m)
      (matEq_symm (scaleMat_reciprocal (nat_nonzero c hc) (matEq_refl _ _ _)))]

#print axioms natural_shift_cell
#print axioms normalize_count_shift

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
