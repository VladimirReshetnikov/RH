import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicFrame

/-! # The power-basis metric as the difference of two scaled identities -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open GaussianPolynomialDeterminantTerms (cell)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_add multiply_negative
  add_congr)
open RationalArgmin (rationalEq)
open RationalBorderScale (border)
open RationalDeterminantOrder (allOnes_at tensor_border)
open RationalDivision (subtract rationalEq_subtract_congr rationalEq_of_eq
  rationalEq_trans rationalEq_recode multiply_one_right)
open RationalKroneckerProduct (matKron_at kron_quo_lt)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j m s : PTm n}

private theorem expand (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply (subtract a b) c ≐ subtract (multiply a c) (multiply c b) :=
  (multiply_commutative _ _).eqTrans ((multiply_add _ _ _).eqTrans
    (add_congr (multiply_commutative _ _) (multiply_negative _ _)))

/-- The first term tests equality of exponents. The second tests equality modulo s. -/
theorem metric_at (p : PTm n) (hi : Γ ⊢[PRAAx] lt i (m*s)) (hj : Γ ⊢[PRAAx] lt j (m*s)) :
    Γ ⊢[PRAAx] rationalEq (cell (metric p m s) i j)
      (subtract (cell (border (p*s) (m*s)) i j) (cell (border s s) (rem i s) (rem j s))) := by
  have qi := kron_quo_lt hi
  have qj := kron_quo_lt hj
  have product := matEq_at (tensor_border (Γ := Γ) p s m s) hi hj
  refine rationalEq_trans (rationalEq_of_eq ((matKron_at _ _ _ _ _ _ _ _ hi hj).eqTrans
    ((multiply_congr (matSub_at _ _ _ _ _ _ qi qj) (.eqRefl _)).eqTrans (expand _ _ _)))) ?_
  refine rationalEq_subtract_congr ?_ ?_
  · exact rationalEq_trans (rationalEq_of_eq (matKron_at _ _ _ _ _ _ _ _ hi hj).eqSymm) product
  · exact rationalEq_trans (rationalEq_of_eq ((multiply_congr (.eqRefl _) (allOnes_at qi qj)).eqTrans
      (multiply_one_right _))) (rationalEq_recode _)

#print axioms metric_at

end LeanProofs.IPRA.Analysis.RationalCyclotomic
