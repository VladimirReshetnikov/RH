import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductLaws
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues

/-! # Determinant and prime valuation of a rational diagonal matrix

Read the diagonal of the upper triangular matrix and apply the finite
product laws to its list of entries. When the entries are nonzero, the
valuation of the determinant is the sum of the valuations of the entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDiagonalDeterminant

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDiagonalMatrix (diagonal subst_diagonal diagonal_diag diagonal_off diagonalProduct
  nonzeroEntries factorBody factor_body_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalPrimeValuation (nonzero value congr_value)
open RationalProductLaws (ratProd_congr_bounded)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTriangularDeterminant (diagCellBody upperTriangular upper_triangular_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem diagonal_upper (S m : PTm n) :
    Γ ⊢[PRAAx] upperTriangular (diagonal S m) m := by
  ipra_enter [hi,hj,hji] using [subst_diagonal]
  exact rationalEq_of_eq (diagonal_off _ _ _ _ hi hj (Order.ne_symm (Common.ne_of_lt hji)))

theorem diagonal_determinant (S m : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant (diagonal S m) m) (diagonalProduct S m) := by
  refine rationalEq_trans (upper_triangular_determinant _ m (diagonal_upper S m)) ?_
  refine ratProd_congr_bounded diagCellBody factorBody m (diagonal S m) S ?_
  ipra_enter [hi] using [subst_diagonal]
  rw [factor_body_at]
  simp only [diagCellBody, inst2, subst_cell, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact rationalEq_of_eq (diagonal_diag _ _ _ _ hi hi (.eqRefl _))

/-- The entry valuation is the ordinary valuation body for this product. -/
def valueBody : ZB := RationalProductValues.values factorBody

def diagonalValuation (p S m : PTm n) : ZT n := valueBody.sum m (pairT p S)
ipra_subst diagonalValuation [ZB.subst_sum, subst_pairT]

theorem value_body_at (p S i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (valueBody.val i (pairT p S)) (value p (entry S i)) := by
  simpa only [valueBody, factor_body_at] using RationalProductValues.values_at (Γ := Γ) factorBody p S i

theorem diagonal_product_valuation (p S m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) :
    Γ ⊢[PRAAx] nonzero (diagonalProduct S m) ⋏
      ZT.eq (value p (diagonalProduct S m)) (diagonalValuation p S m) := by
  have h : Γ ⊢[PRAAx] RationalProductValues.regular factorBody m S := by
    simpa only [RationalProductValues.regular, factor_body_at, nonzeroEntries] using hs
  exact RationalProductValues.value_product hp h

theorem diagonal_determinant_valuation (p S m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) :
    Γ ⊢[PRAAx] nonzero (determinant (diagonal S m) m) ⋏
      ZT.eq (value p (determinant (diagonal S m) m)) (diagonalValuation p S m) := by
  have h := diagonal_product_valuation p S m hp hs
  have t := congr_value p (determinant (diagonal S m) m) _ hp h.andE₁ (diagonal_determinant S m)
  exact .andI t.andE₁ (ZT.derive ((ZT.toZ_eq t.andE₂).trans (ZT.toZ_eq h.andE₂)))

#print axioms diagonal_upper
#print axioms diagonal_determinant
#print axioms value_body_at
#print axioms diagonal_product_valuation
#print axioms diagonal_determinant_valuation

end LeanProofs.IPRA.Analysis.RationalDiagonalDeterminant
