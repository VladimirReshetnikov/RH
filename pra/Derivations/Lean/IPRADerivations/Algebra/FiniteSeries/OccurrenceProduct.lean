import IPRADerivations.Algebra.FiniteSeries.CartesianSums
import IPRADerivations.Algebra.FiniteSeries.MonomialProduct
import IPRADerivations.Algebra.FiniteSeries.OccurrenceList
import IPRADerivations.Algebra.FiniteSeries.OccurrencePairs

/-! # Multiplying occurrence lists by adding addresses and multiplying coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem occurrence_product_at (a c b d : PTm 2) (q F R S N k x y i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] jetMul q F R S N
        (inst2 (occurrenceBody a c) i (occurrenceData q F N x))
        (inst2 (occurrenceBody b d) j (occurrenceData q F N y)) ≐
      inst2 (occurrenceBody (pairAddress a b) (pairCoeff c d)) (i*k+j)
        (occurrenceData q F N (pairData q F R S k x y)) := by
  refine (jet_mul_congr _ _ _ _ _ (occurrence_at _ _ _ _ _ _ _) (occurrence_at _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_monomial_mul _ _ _ _ _ _ _ _ _ hq).eqTrans (Prf.eqSymm ?_)
  exact (occurrence_at _ _ _ _ _ _ _).eqTrans (jet_monomial_congr _ _ _
    (pair_address_block _ _ _ _ _ _ _ _ _ _ _ hj) (pair_coeff_block _ _ _ _ _ _ _ _ _ _ _ hj))

/-- Multiply two evaluations by enumerating ordered pairs of occurrences.
Every pair contributes once, even if several pairs have the same address.
If either count is zero the product list is empty. Addresses beyond the
table size are handled by the monomial multiplication identity. -/
theorem eval_product (a c b d : PTm 2) (q F R S N m k x y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (evalOccurrences a c q F N m x) (evalOccurrences b d q F N k y) ≐
      evalOccurrences (pairAddress a b) (pairCoeff c d) q F N (m*k) (pairData q F R S k x y) := by
  unfold evalOccurrences
  refine jet_sum_mul_sum _ _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_jetProductRow,subst_occurrenceData,subst_pairData]
  unfold jetProductRow
  ipra_enter [hj] with [hq] using [subst_occurrenceData,subst_pairData]
  exact occurrence_product_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hj

#print axioms occurrence_product_at
#print axioms eval_product

end LeanProofs.IPRA.Algebra.FiniteSeries
