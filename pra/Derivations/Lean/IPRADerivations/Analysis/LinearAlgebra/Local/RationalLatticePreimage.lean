import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexDivisor

/-! # Pulling back a finite-index lattice along an integral matrix

For integral X and a nonsingular integral A, the preimage of the columns
of A under X has index dividing |det A|. Saturate the graph of A⁻¹ X.
Its first block is the preimage basis. The second gives coordinates in A. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLatticePreimage

open_ipra
open PairedDiscriminants (magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGraphProduct (integer_graph factor)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A X p q : PTm n}

def basis (A X q p : PTm n) :=
  RationalGraphColumns.S (matMul (ratInv A q) X q q p) q p

def quotient (A X q p : PTm n) :=
  RationalGraphColumns.Y (matMul (ratInv A q) X q q p) q p

theorem spec (ix : Γ ⊢[PRAAx] integerRect X q p) (ia : Γ ⊢[PRAAx] integerMatrix A q)
    (na : Γ ⊢[PRAAx] nonzero (determinant A q)) :
    let S := basis A X q p
    let Y := quotient A X q p
    Γ ⊢[PRAAx] integerMatrix S p ⋏ nonzero (determinant S p) ⋏ integerRect Y q p ⋏
      matEq (matMul X S q p p) (matMul A Y q q p) q p ⋏
      dvd (magnitude (determinant S p)) (magnitude (determinant A q)) ⋏
      le (magnitude (determinant S p)) (magnitude (determinant A q)) := by
  intro S Y
  let B := matMul (ratInv A q) X q q p
  have h := RationalGraphColumns.spec (Γ := Γ) B q p
  ipra_rcases h as ⟨is,iy,id,inv,eq,ns⟩
  have ab : Γ ⊢[PRAAx] matEq (matMul A B q q p) X q p :=
    matEq_trans (matEq_symm (matMul_assoc _ _ _ q q q p))
      (matEq_trans (matMul_congr_left X q q p (ratInv_mul_right A q na)) (matMul_id_left X q p))
  have lift := matEq_trans (matMul_congr_left S q p p (matEq_symm ab))
    (matEq_trans (matMul_assoc A B S q q p p) (matMul_congr_right A q q p eq))
  have idx := RationalIndexDivisor.index (integer_graph id ix ia) is ia na (factor inv lift)
  exact .andI is (.andI ns (.andI iy (.andI lift idx)))

#print axioms spec

end LeanProofs.IPRA.Analysis.RationalLatticePreimage
