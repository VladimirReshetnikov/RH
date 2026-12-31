import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalFactorialMonomial

/-! # Factorial weights with independently parameterized coefficients and bases -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFactorialProduct

open_ipra
open LeanProofs.IPRA.PairedSum (fstB sndB inst2_fstB inst2_sndB)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteProduct (product)
open RationalFiniteSum (sum sum_ext termwiseEq term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_left (F : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (fstB F)) N (pairT x y) ≐ ap2 (prodF F) N x := by
  apply prod_congr_bounded
  ipra_enter [_hi]
  rw [inst2_fstB]
  exact congrInst2 _ (.eqRefl _) (fst_pair _ _)

theorem sum_right (r : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] sum (sndB r) N (pairT x y) ≐ sum r N y := by
  apply sum_ext
  unfold termwiseEq term
  ipra_enter [_hi] using [subst_rationalEq,subst_inst2]
  rw [inst2_sndB]
  exact rationalEq_of_eq (congrInst2 _ (.eqRefl _) (snd_pair _ _))

theorem paired (F r d : PTm 2) (N x y : PTm n) {D : PTm n}
    (rows : Γ ⊢[PRAAx] nonnegativeRows (sndB r) N (pairT x y))
    (degree : Γ ⊢[PRAAx] ap2 (sumF (fstB d)) N (pairT x y) ≐ D) :
    Γ ⊢[PRAAx] rationalLE (product (terms (fstB F) (sndB r) (fstB d)) N (pairT x y))
      (weight (ap2 (prodF F) N x) (sum r N y) D) := by
  refine rationalLE_congr (.eqRefl _) ?_ (finite (fstB F) _ (fstB d) _ _ rows)
  ipra_rw [product_left F N x y,sum_right r N x y,degree] using [subst_weight]

#print axioms product_left
#print axioms sum_right
#print axioms paired

end LeanProofs.IPRA.Analysis.RationalFactorialProduct
