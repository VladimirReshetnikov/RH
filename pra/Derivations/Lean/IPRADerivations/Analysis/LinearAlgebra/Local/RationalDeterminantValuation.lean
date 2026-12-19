import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSmith
import IPRADerivations.Core.IntegerEquality

/-! # Prime valuations of determinants under matrix equality and multiplication

The two product rules share the same scalar calculation. One starts from
nonzero determinants of the factors. The other starts from a nonzero
determinant of a matrix represented by their product.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra (matEq matMul determinant_congr_matEq determinant_matMul)
open RationalPrimeValuation (nonzero value congr_value value_multiply)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem det_val_of_matEq {p A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq A B m m) (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏
      ZT.eq (value p (determinant A m)) (value p (determinant B m)) :=
  congr_value p _ _ hp hB (determinant_congr_matEq A B m heq)

private theorem value_of_product {p x a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] rationalEq x (multiply a b))
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) (value p a + value p b) := by
  have prod := value_multiply p a b hp ha hb
  have hx := congr_value p x _ hp prod.andE₁ heq
  exact .andI hx.andE₁ (ZT.eq_trans hx.andE₂ prod.andE₂)

theorem det_val_mul_right {p A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m)) (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul A B m m m) m) ⋏
      ZT.eq (value p (determinant (matMul A B m m m) m))
        (value p (determinant A m) + value p (determinant B m)) :=
  value_of_product hp (determinant_matMul A B m) hA hB

theorem det_val_split_mul {p P A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq P (matMul A B m m m) m m)
    (hP : Γ ⊢[PRAAx] nonzero (determinant P m)) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ nonzero (determinant B m) ⋏
      ZT.eq (value p (determinant P m)) (value p (determinant A m) + value p (determinant B m)) := by
  have hdet := rationalEq_trans (determinant_congr_matEq P (matMul A B m m m) m heq)
    (determinant_matMul A B m)
  have hprod := nonzero_of_rationalEq hP (rationalEq_symm hdet)
  have nz := (nonzero_multiply_iff (determinant A m) (determinant B m)).iffMp hprod
  exact .andI nz.andE₁ (.andI nz.andE₂ (value_of_product hp hdet nz.andE₁ nz.andE₂).andE₂)

#print axioms det_val_of_matEq
#print axioms det_val_mul_right
#print axioms det_val_split_mul

end LeanProofs.IPRA.Analysis.RationalDeterminantValuation
