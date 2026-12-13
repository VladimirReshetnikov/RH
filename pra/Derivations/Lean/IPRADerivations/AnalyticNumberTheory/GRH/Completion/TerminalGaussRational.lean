import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussLocalGlobal

/-! Gauss's lemma for monic polynomials under a common rational rescaling of their roots. -/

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

variable (T S P Q N M : PTm n)

theorem monic_primes :
    Γ ⊢[PRAAx] Fm.iff (atPrimes T S (product (monic P N) (monic Q M) N M) (N+M))
      (atPrimes T S (monic P N) N ⋏ atPrimes T S (monic Q M) M) := by
  refine .andI ?_ ?_
  · ipra_enter [h]
    apply Prf.andI
    · conv => rhs; unfold atPrimes
      ipra_enter [hp] with [h] using [subst_atPrimes,subst_product,subst_monic]
      exact (descent _ _ _ _ _ _ _ hp (unit _ _ _ hp) (unit _ _ _ hp)
        (at_prime _ _ _ _ _ hp h)).andE₁
    · conv => rhs; unfold atPrimes
      ipra_enter [hp] with [h] using [subst_atPrimes,subst_product,subst_monic]
      exact (descent _ _ _ _ _ _ _ hp (unit _ _ _ hp) (unit _ _ _ hp)
        (at_prime _ _ _ _ _ hp h)).andE₂
  · ipra_enter [h]
    conv => rhs; unfold atPrimes
    ipra_enter [hp] with [h] using [subst_atPrimes,subst_product,subst_monic]
    exact all_product _ _ _ _ _ _ _ hp (at_prime _ _ _ _ _ hp h.andE₁)
      (at_prime _ _ _ _ _ hp h.andE₂)

theorem rational (ht : Γ ⊢[PRAAx] le one T) (hs : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] Fm.iff (integralScale T S (product (monic P N) (monic Q M) N M) (N+M))
      (integralScale T S (monic P N) N ⋏ integralScale T S (monic Q M) M) := by
  have a := local_global T S (monic P N) N ht hs
  have b := local_global T S (monic Q M) M ht hs
  have c := local_global T S (product (monic P N) (monic Q M) N M) (N+M) ht hs
  have g := monic_primes (Γ := Γ) T S P Q N M
  refine .andI ?_ ?_
  · ipra_enter [h] with [a,b,c,g]
    have e := g.iffMp (c.iffMp h)
    exact .andI (a.iffMpr e.andE₁) (b.iffMpr e.andE₂)
  · ipra_enter [h] with [a,b,c,g]
    exact c.iffMpr (g.iffMpr (.andI (a.iffMp h.andE₁) (b.iffMp h.andE₂)))

theorem rational_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (let u := var 0; let v := var 1; let f := var 2; let g := var 3
     let r := var 4; let s := var 5
     le one u ⟶ le one v ⟶
       Fm.iff (integralScale u v (product (monic f r) (monic g s) r s) (r+s))
         (integralScale u v (monic f r) r ⋏ integralScale u v (monic g s) s)) := by
  apply closeUniv
  ipra_enter [ht,hs]
  exact rational _ _ _ _ _ _ ht hs

#print axioms monic_primes
#print axioms rational
#print axioms rational_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
