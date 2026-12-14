import IPRADerivations.Analysis.FiniteOperations.FiniteProducts.Products
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Factorials of even arguments

Pair the factors 2i+1 and 2i+2 of (2j)! and pull one factor of two
out of each even term. The odd factors are kept as an indexed product. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Combinatorics.FactorialEven

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_product_succ (j : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (succ (var 0 + var 0))) (succ j) zero ≐
      ap2 (prodF (succ (var 0 + var 0))) j zero * succ (j+j) := by
  refine (prod_succ _ _ _).eqTrans (congrMul (.eqRefl _) ?_)
  simp
  exact .eqRefl _

theorem fact_even (j : PTm n) :
    Γ ⊢[PRAAx] fact (j+j) ≐ ap2 (prodF (succ (var 0 + var 0))) j zero * pw two j * fact j := by
  ipra_induct j using [fact,pw]
  · ipra_rw [add_zero,fact_zero,prod_zero,pw_zero]
    ipra_ring
  · ipra_step [ih] using [fact,pw]
    ipra_rw [add_succ,succ_add,fact_succ,fact_succ,ih,odd_product_succ,pw_succ,fact_succ]
    ipra_ring

theorem fact_two_mul (j : PTm n) :
    Γ ⊢[PRAAx] fact (two*j) ≐ ap2 (prodF (succ (var 0 + var 0))) j zero * pw two j * fact j :=
  (congrAp2 factF (show Γ ⊢[PRAAx] two*j ≐ j+j by ipra_ring) (.eqRefl zero)).eqTrans
    (fact_even j)

#print axioms odd_product_succ
#print axioms fact_even
#print axioms fact_two_mul

end LeanProofs.IPRA.Combinatorics.FactorialEven
