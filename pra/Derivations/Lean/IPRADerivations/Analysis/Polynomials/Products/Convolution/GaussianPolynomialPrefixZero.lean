import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialLowPrefix
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct
import IPRADerivations.Core.CongruenceTactic

/-! # Evaluation at zero of a polynomial prefix and a truncated product

The table stores the constant coefficient last. The final lookup survives
truncation at every requested degree, even if the table is extended. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialLowPrefix

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate hornerF horner_succ qadd qmul qzero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `P(0)` is the recoded last entry of a table of length `m + 1`. -/
theorem evaluate_zero (P m : PTm n) (h : Γ ⊢[PRAAx] length P ≐ succ m) :
    Γ ⊢[PRAAx] evaluate P qzero ≐ qadd qzero (entry P m) :=
  (congrAp3 hornerF h (.eqRefl P) (.eqRefl qzero)).eqTrans
    ((horner_succ P qzero m).eqTrans (qadd_congr (qmul_zero_right _) (.eqRefl _)))

theorem evaluate_congr {P z z' : PTm n} (h : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] evaluate P z ≐ evaluate P z' := by
  ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [.eqRefl P, h]

/-- **A truncated table has the same value at zero.** -/
theorem truncated_zero (P D d : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D) :
    Γ ⊢[PRAAx] evaluate (polynomial P D d) qzero ≐ evaluate P qzero :=
  (evaluate_zero (polynomial P D d) d (polynomial_length P D d)).eqTrans
    ((qadd_congr (.eqRefl qzero)
        ((polynomial_lookup P D d d (le_refl d)).eqTrans
          (entry_congr (.eqRefl P) ((congrMonus (.eqRefl D) (monus_self d)).eqTrans (monus_zero D))))).eqTrans
      (evaluate_zero P D hP).eqSymm)

/-- **The truncated product at zero is the product of the values at zero.** -/
theorem truncated_product_zero (G H N M d : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) :
    Γ ⊢[PRAAx] evaluate (polynomial (product G H N M) (N+M) d) qzero ≐
      qmul (evaluate G qzero) (evaluate H qzero) :=
  (truncated_zero (product G H N M) (N+M) d (product_length G H N M)).eqTrans
    (product_evaluation G H N M qzero hG hH)

#print axioms evaluate_zero
#print axioms evaluate_congr
#print axioms truncated_zero
#print axioms truncated_product_zero

end LeanProofs.IPRA.Analysis.GaussianPolynomialLowPrefix
