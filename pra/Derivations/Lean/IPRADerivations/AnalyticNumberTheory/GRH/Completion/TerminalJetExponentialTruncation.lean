import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialSeries
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialOrder

/-! Exact coefficient stabilization of the finite exponential. The
coefficient of degree k receives no further contributions after m=k
if the normalized coupling has constant coefficient zero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

export LeanProofs.IPRA.Analysis.RationalPolynomialOrder
  (add_zero_right multiply_zero_left multiply_zero_right starts subst_starts starts_at
   padded_zero coefficient_vanishes product_starts orderBit subst_orderBit order_test
   starts_zero starts_one prefix_starts power_starts)

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArithmetic (select_zero select_one subst_multiply)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem summand_vanishes (p D I W A N k r m : PTm n)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ scalarZero) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] summand p D I W A N k r m ≐ scalarZero := by
  ipra_cases (eq_or_ne (residue p D I m) r) as [yes,no] with [ha,hk]
  · refine (select_one _ _ _ (eqb_of_eq yes)).eqTrans ?_
    have e := coefficient_vanishes W _ (succ N) (m*N) zero (m*one) k
      (starts_zero _ _) (power_starts A N one m (starts_one _ _ ha))
      (le_congr (.eqRefl _) ((zero_add _).eqTrans (Common.mul_one_right _)).eqSymm hk)
    unfold weightedTerm
    ipra_rw [e] using [subst_multiply]
    exact multiply_zero_right _
  · exact select_zero _ _ _ (eqb_of_ne no)

theorem stable_step (p D I W A N k r m : PTm n)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ scalarZero) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] series p D I W A N k r (succ m) ≐ series p D I W A N k r m :=
  (series_step _ _ _ _ _ _ _ _ _).eqTrans
    ((RationalAlgebra.add_congr (.eqRefl _) (summand_vanishes _ _ _ _ _ _ _ _ _ ha hk)).eqTrans
      (add_zero_right _ (RationalFiniteSum.sum_well_formed _ _ _)))

private theorem stable_tail (p D I W A N k r j : PTm n)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ scalarZero) :
    Γ ⊢[PRAAx] series p D I W A N k r (succ k+j) ≐ series p D I W A N k r (succ k) := by
  ipra_induct_upto j using [subst_series]
  · ipra_rw [add_zero] using [subst_series]
  · ipra_step [ih,_hi] with [ha] using [subst_series,subst_entry,subst_scalarZero]
    ipra_rw [add_succ] using [subst_series]
    exact (stable_step _ _ _ _ _ _ _ _ _ ha (le_add_right _ _)).eqTrans ih

theorem series_stable (p D I W A N k r H : PTm n)
    (ha : Γ ⊢[PRAAx] entry A zero ≐ scalarZero) (hk : Γ ⊢[PRAAx] lt k H) :
    Γ ⊢[PRAAx] series p D I W A N k r H ≐ series p D I W A N k r (succ k) := by
  ipra_rw [eq_add_of_le hk] using [subst_series]
  exact stable_tail _ _ _ _ _ _ _ _ _ ha

#print axioms summand_vanishes
#print axioms stable_step
#print axioms series_stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
