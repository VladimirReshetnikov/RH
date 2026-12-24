import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularAffineLine

/-! # Entries along a coordinate axis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (add)
open RationalBlockTriangular (matAdd_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_add_zero_right)
open RationalMatrixScaling (scaleMat scaleMat_at)
open RationalSignedInteger (natCode natCode_add natCode_congr natCode_multiply)
open RationalStarAlgebraTraceForm (stdCol stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P d i k : PTm n}

private theorem axis_at (P a b : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hit : Γ ⊢[PRAAx] cell (stdCol d i) k zero ≐ natCode b) :
    Γ ⊢[PRAAx] cell (column P (stdCol d i) d a) k zero ≐ add (cell P k zero) (natCode (a*b)) := by
  have scaled := scaleMat_at (natCode a) (stdCol d i) d one k zero hk (le_refl one)
  have val := (scaled.eqTrans (multiply_congr (.eqRefl _) hit)).eqTrans (natCode_multiply a b)
  exact (matAdd_at P (scaleMat (natCode a) (stdCol d i) d one) d one k zero hk (le_refl one)).eqTrans
    (add_congr (.eqRefl _) val)

theorem axis_diag (a : PTm n) (hi : Γ ⊢[PRAAx] lt i d)
    (p : Γ ⊢[PRAAx] cell P i zero ≐ natCode zero) :
    Γ ⊢[PRAAx] rationalEq (cell (column P (stdCol d i) d a) i zero) (natCode a) := by
  have e := axis_at P a one hi (stdCol_diag d i i hi hi (.eqRefl i))
  exact rationalEq_of_eq (((e.eqTrans (add_congr p (natCode_congr (Common.mul_one_right a)))).eqTrans
    (natCode_add zero a)).eqTrans (natCode_congr (zero_add a)))

theorem axis_off (P a : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d)
    (ne : Γ ⊢[PRAAx] neg (k ≐ i)) :
    Γ ⊢[PRAAx] rationalEq (cell (column P (stdCol d i) d a) k zero) (cell P k zero) := by
  have e := axis_at P a zero hk (stdCol_off d i k hk hi ne)
  exact rationalEq_trans (rationalEq_of_eq (e.eqTrans (add_congr (.eqRefl _) (natCode_congr (mul_zero a)))))
    (rationalEq_add_zero_right _)

#print axioms axis_diag
#print axioms axis_off

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
