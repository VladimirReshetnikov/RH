import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussCoverage
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm

/-! Recover the single scaled integer divisibility from all prime inequalities, allowing a zero numerator. -/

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
open RationalSupMetric (subst_numeratorOf subst_denominatorOf)
open RationalPrimeValuation (nonzero subst_nonzero)
open Valuation (prime_of_isP)
open BinomialLcm (dvd_of_all_val_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def everyPrime (T S x k : PTm n) :=
  Fm.all (prime (var 0) ⟶ pays (var 0) (Syn.shift x)
    (val (var 0) (Syn.shift T)) (val (var 0) (Syn.shift S)) (Syn.shift k))

ipra_subst everyPrime [subst_prime,subst_pays,subst_val,Syn.shift_subst,Syn.subst_shift]

theorem local_bound (p T S x k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one T) (hs : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] nonzero x)
    (h : Γ ⊢[PRAAx] pays p x (val p T) (val p S) k) :
    Γ ⊢[PRAAx] le (val p (denominatorOf x * pw S k))
      (val p (zabs (numeratorOf x) * pw T k)) := by
  have d := val_mul hp (Common.pos_of_one_le (denominator_positive x)) (pw_pos' (Common.pos_of_one_le hs) k)
  have u := val_mul hp (Common.pos_of_one_le hx) (pw_pos' (Common.pos_of_one_le ht) k)
  refine le_congr (d.eqTrans (congrAdd (.eqRefl _) (val_power _ _ _ hp hs))).eqSymm
    (u.eqTrans (congrAdd (.eqRefl _) (val_power _ _ _ hp ht))).eqSymm ?_
  have e := h.impE hx
  change _ ⊢[PRAAx] le (zero + (val p (denominatorOf x) + (k*val p S + zero*val p T)))
    ((val p (zabs (numeratorOf x)) + (k*val p T + zero*val p S)) + zero) at e
  exact le_congr (by ipra_ring) (by ipra_ring) e

theorem clear_of_local (T S x k : PTm n) (ht : Γ ⊢[PRAAx] le one T) (hs : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] everyPrime T S x k) : Γ ⊢[PRAAx] clears T S x k := by
  ipra_cases (zero_or_succ (zabs (numeratorOf x))) as [hz,hx] with [ht,hs,h]
  · exact dvd_congr ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (rem_zero _)
  have nz : _ ⊢[PRAAx] nonzero x := Common.one_le_of_pos hx
  apply dvd_of_all_val_le
    (Common.pos_of_one_le (Common.one_le_mul _ _ (denominator_positive _) (pw_one_le hs k)))
    (Common.pos_of_one_le (Common.one_le_mul _ _ nz (pw_one_le ht k)))
  ipra_enter [hp] with [ht,hs,nz,h] using [subst_nonzero,subst_everyPrime,subst_val,subst_denominatorOf,subst_numeratorOf]
  have pr := prime_of_isP hp
  apply local_bound _ _ _ _ _ pr ht hs nz
  ipra_scope p sh Δ
  ipra_elim h at p with [pr] using [everyPrime,subst_prime,subst_pays,subst_val]

#print axioms local_bound
#print axioms clear_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
