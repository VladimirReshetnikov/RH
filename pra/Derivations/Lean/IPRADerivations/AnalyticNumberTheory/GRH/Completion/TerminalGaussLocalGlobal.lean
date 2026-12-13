import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussDivisor

/-! The scaled product has integral coefficients exactly when its weighted valuations pass at all primes. -/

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
open TerminalLatticeSample.Pairing (monic subst_monic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPrimes (T S P N : PTm n) :=
  Fm.all (prime (var 0) ⟶ allPaid (var 0) (val (var 0) (Syn.shift T))
    (val (var 0) (Syn.shift S)) (Syn.shift P) (Syn.shift N))

ipra_subst atPrimes [subst_prime,subst_allPaid,subst_val,Syn.shift_subst,Syn.subst_shift]

theorem at_prime (p T S P N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] atPrimes T S P N) :
    Γ ⊢[PRAAx] allPaid p (val p T) (val p S) P N := by
  ipra_elim h at p with [hp] using [atPrimes,subst_prime,subst_allPaid,subst_val]

theorem at_entry (T S P N k : PTm n) (h : Γ ⊢[PRAAx] atPrimes T S P N)
    (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] everyPrime T S (entry P k) k := by
  unfold everyPrime
  ipra_enter [hp] with [h,hk] using [subst_atPrimes]
  exact entry_paid _ _ _ _ _ _ (at_prime _ _ _ _ _ hp h) hk

theorem local_global (T S P N : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hs : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] Fm.iff (integralScale T S P N) (atPrimes T S P N) := by
  refine .andI ?_ ?_
  · unfold atPrimes
    ipra_enter [h,hp] with [ht,hs] using [subst_integralScale]
    exact paid_at _ _ _ _ _ _ _ hp ht hs (le_congr (add_comm _ _) (.eqRefl _) (le_refl _)) h
  · ipra_enter [h] with [ht,hs]
    unfold integralScale
    ipra_enter [hk] with [ht,hs,h] using [subst_atPrimes]
    exact clear_of_local _ _ _ _ ht hs (at_entry _ _ _ _ _ h hk)

#print axioms at_prime
#print axioms at_entry
#print axioms local_global

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
