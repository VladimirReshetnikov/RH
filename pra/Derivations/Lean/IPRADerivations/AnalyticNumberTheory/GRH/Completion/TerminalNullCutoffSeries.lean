import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffOrder

/-! Stabilization of the original rational exponential at any
known positive order t. In the normal form t can be taken equal
to two even when the edge exponent e is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (select_zero select_one subst_multiply)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (starts subst_starts starts_zero power_starts multiply_zero_right
  coefficient_vanishes weightedTerm residue summand series subst_series series_step add_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem high_summand_zero (p D I W A N k r m t : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) t) (hk : Γ ⊢[PRAAx] lt k (m*t)) :
    Γ ⊢[PRAAx] summand p D I W A N k r m ≐ scalarZero := by
  ipra_cases (eq_or_ne (residue p D I m) r) as [yes,no] with [ha,hk]
  · refine (select_one _ _ _ (eqb_of_eq yes)).eqTrans ?_
    have e := coefficient_vanishes W _ (succ N) (m*N) zero (m*t) k
      (starts_zero _ _) (power_starts A N t m ha)
      (le_congr (.eqRefl _) (zero_add _).eqSymm hk)
    unfold weightedTerm
    ipra_rw [e] using [subst_multiply]
    exact multiply_zero_right _
  exact select_zero _ _ _ (eqb_of_ne no)

theorem high_series_step (p D I W A N k r m t : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) t) (hk : Γ ⊢[PRAAx] lt k (m*t)) :
    Γ ⊢[PRAAx] series p D I W A N k r (succ m) ≐ series p D I W A N k r m :=
  (series_step _ _ _ _ _ _ _ _ _).eqTrans
    ((RationalAlgebra.add_congr (.eqRefl _) (high_summand_zero _ _ _ _ _ _ _ _ _ _ ha hk)).eqTrans
      (add_zero_right _ (RationalFiniteSum.sum_well_formed _ _ _)))

private theorem high_series_tail (p D I W A N k r m t j : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) t) (hk : Γ ⊢[PRAAx] lt k (m*t)) :
    Γ ⊢[PRAAx] series p D I W A N k r (m+j) ≐ series p D I W A N k r m := by
  ipra_induct_upto j using [subst_series]
  · ipra_rw [add_zero] using [subst_series]
  · ipra_step [ih,_hi] with [ha,hk] using [subst_series,subst_starts]
    ipra_rw [add_succ] using [subst_series]
    have bound := lt_of_lt_of_le hk (mul_le_mul_right _ (le_add_right _ (var 0)))
    exact (high_series_step _ _ _ _ _ _ _ _ _ _ ha bound).eqTrans ih

theorem high_series_stable (p D I W A N k r H t : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) t) (ht : Γ ⊢[PRAAx] le one t)
    (hk : Γ ⊢[PRAAx] lt (quo k t) H) :
    Γ ⊢[PRAAx] series p D I W A N k r H ≐ series p D I W A N k r (succ (quo k t)) := by
  have cut := lt_congr (.eqRefl _) (mul_comm _ _)
    (Division.lt_mul_succ_quo (x := k) (Common.pos_of_one_le ht))
  ipra_rw [eq_add_of_le hk] using [subst_series]
  exact high_series_tail _ _ _ _ _ _ _ _ _ _ _ ha cut

#print axioms high_summand_zero
#print axioms high_series_step
#print axioms high_series_stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
