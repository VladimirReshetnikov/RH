import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Algebra.FiniteSeries.JetPrefixRules

/-! # The product of divided-power tables at two lengths

The entry of index `i` of a product of tables is a binomial convolution of
the entries of index at most `i` of the factors, with no length in it
(`table_mul_at`). So the products of two pairs of tables that agree through
`j`, computed at two lengths above `j`, agree through `j`
(`table_mul_agree`). The same statement for powers and evaluations is in
`TableLength`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_mul_agree (q F R S N M A B C D j : PTm n) (hN : Γ ⊢[PRAAx] lt j N)
    (hM : Γ ⊢[PRAAx] lt j M) (left : Γ ⊢[PRAAx] sameThrough A C j)
    (right : Γ ⊢[PRAAx] sameThrough B D j) :
    Γ ⊢[PRAAx] sameThrough (tableMul q F R S N A B) (tableMul q F R S M C D) j := by
  unfold sameThrough
  ipra_enter [hl] with [hN,hM,left,right] using
    [subst_tableMul,Foundations.SequencePrefix.subst_sameThrough]
  refine (table_mul_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt hl hN)).eqTrans (Prf.eqTrans ?_
    (table_mul_at _ _ _ _ _ _ _ _ (lt_of_le_of_lt hl hM)).eqSymm)
  exact binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _
    (jet_entry_through left hl) (jet_entry_through right hl)

#print axioms table_mul_agree

end LeanProofs.IPRA.Algebra.DividedPowers
