import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetCounts

/-! Compute each local order as the valuation of the absolute
numerator. For integral determinants the denominator contributes zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def determinant (G s h : PTm n) := scalarDet (cell G s h) h
ipra_subst determinant

def exponent (p G s h : PTm n) :=
  Valuation.val p (zabs (numeratorOf (fstT (determinant G s h))))
ipra_subst exponent [FactorVector.subst_val,subst_zabs,subst_numeratorOf]

def orderBody : PTm 3 := exponent (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

def orderTable (p G Q N : PTm n) := table orderBody Q N (pairT p G)
ipra_subst orderTable

theorem order_at (p G Q N s h : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] cell (orderTable p G Q N) s h ≐ exponent p G s h := by
  refine (table_lookup orderBody _ _ _ _ _ hs hh).eqTrans ?_
  ipra_eval [orderBody,subst_exponent]

theorem order_of_integral (p G s h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] realNonzero (determinant G s h))
    (hi : Γ ⊢[PRAAx] integral p (fstT (determinant G s h))) :
    Γ ⊢[PRAAx] priced p (determinant G s h) (exponent p G s h) :=
  .andI nz (congrAdd (.eqRefl _) (denominator_valuation_zero _ _ hp hi).eqSymm)

#print axioms order_at
#print axioms order_of_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
