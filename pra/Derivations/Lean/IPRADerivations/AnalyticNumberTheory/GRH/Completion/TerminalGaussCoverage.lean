import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussMultiple
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation

/-! A single rational rescaling can cover many primes, including primes of negative net price. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive)
open Valuation (val pw_pos')
open ValuationMul (val_one val_mul val_congr)
open ValuationAdd (val_mono)
open FactorVector (subst_val)
open Fermat (subst_prime)
open Primes (prime)
open TerminalIndexedValuation (pays subst_pays)
open RationalPolynomialProductGaussianEmbedding (product subst_product)
open TerminalIndexedHomogeneous (prices)
open TerminalPrimeRecurrence (pays_iff)

export RationalScaleValuation (clears subst_clears compare val_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def covers (p a b T S : PTm n) := le (val p T + b) (val p S + a)
def integralScale (T S P N : PTm n) :=
  Fm.all (le (var 0) (Syn.shift N) ⟶
    clears (Syn.shift T) (Syn.shift S) (entry (Syn.shift P) (var 0)) (var 0))

ipra_subst covers [subst_val]
ipra_subst integralScale [subst_clears, Syn.shift_subst,Syn.subst_shift]

theorem paid_of_clear (p a b T S x k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one T) (hs : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] covers p a b T S) (h : Γ ⊢[PRAAx] clears T S x k) :
    Γ ⊢[PRAAx] pays p x a b k := by
  unfold pays
  ipra_enter [hx] with [hp,ht,hs,hc,h]
  have u := compare p T S x k hp ht hs hx h
  unfold covers at hc
  have v := mul_le_mul_left k hc
  change _ ⊢[PRAAx] le (zero + (val p (denominatorOf x) + (k*b + zero*a)))
    ((val p (zabs (numeratorOf x)) + (k*a + zero*b)) + zero)
  ipra_le! with [u,v]

theorem paid_at (p a b T S P N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one T) (hs : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] covers p a b T S) (h : Γ ⊢[PRAAx] integralScale T S P N) :
    Γ ⊢[PRAAx] allPaid p a b P N := by
  unfold allPaid
  ipra_enter [hi] with [hp,ht,hs,hc,h] using [subst_prime,subst_covers,subst_integralScale]
  apply paid_of_clear _ _ _ _ _ _ _ hp ht hs hc
  ipra_scope i sh Δ
  ipra_elim h at i with [hi] using [integralScale,subst_clears]

#print axioms paid_of_clear
#print axioms paid_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
