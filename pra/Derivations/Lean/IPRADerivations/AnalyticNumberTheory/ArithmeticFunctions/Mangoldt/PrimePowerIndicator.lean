import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius
import IPRADerivations.Foundations.BoundedSyntax

/-! # Detecting positive powers of primes

Recover the candidate base from the least prime factor and the exponent
from its valuation. The lower bound on the input excludes zero and one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerIndicator

open_ipra
open Primes (lpf lpf_dvd lpf_prime prime)
open Valuation (val subst_val val_eq_succ_pred_of_dvd)
open ValuationMul (val_pw)
open Mobius (congrVal)
open FactorVector (subst_lpf prime_dvd_pw)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bit_cases bounded_reflection)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The least prime factor, with the search input padded to two at
the indices zero and one. -/
def base (N : PTm n) : PTm n := lpf (succ (succ (monus N two)))

def exponent (N : PTm n) : PTm n := val (base N) N

ipra_subst base [subst_lpf]
ipra_subst exponent [subst_val,subst_base]

theorem base_prime (N : PTm n) : Γ ⊢[PRAAx] prime (base N) := lpf_prime (monus N two)

private theorem padded_index (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] succ (succ (monus N two)) ≐ N :=
  ((eq_add_of_le hN).eqTrans (by ipra_ring)).eqSymm

theorem base_divides (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] dvd (base N) N ⋏ le (base N) N := by
  have eq := padded_index N hN
  have d := lpf_dvd (Γ := Γ) (monus N two)
  exact .andI ((congrAp2 remF eq (.eqRefl _)).eqSymm.eqTrans d.andE₁)
    (le_congr (.eqRefl _) eq d.andE₂)

theorem base_of_dvd_power (p N j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (large : Γ ⊢[PRAAx] le two N) (div : Γ ⊢[PRAAx] dvd N (pw p j)) :
    Γ ⊢[PRAAx] base N ≐ p := by
  have h := base_prime (Γ := Γ) N
  have d := dvd_trans_all (base_divides N large).andE₁ div
  exact prime_eq_of_dvd hp h.andE₁ (prime_dvd_pw h d)

theorem base_at_power (p j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] base (pw p j) ≐ p :=
  base_of_dvd_power p _ j hp (le_trans hp.andE₁ (le_base_pw hj)) (dvd_refl _)

private def supportSyntax : BFm 3 :=
  .and (.le (var 2) (var 0)) (.eq (var 1) (var 0))

/-- The indicator is one exactly at a positive power of a prime. -/
def indicator (N : PTm n) : PTm n :=
  bit supportSyntax ![N,pw (base N) (exponent N),two]

theorem subst_indicator {m : ℕ} (σ : Fin n → PTm m) (N : PTm n) :
    Syn.subst σ (indicator N) = indicator (Syn.subst σ N) := by
  simp only [indicator,bit_subst,subst_vecCons,subst_vecEmpty,pw,subst_ap2,subst_base,subst_exponent,
    two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem indicator_iff (N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (indicator N ≐ one)
      (le two N ⋏ (pw (base N) (exponent N) ≐ N)) := by
  simpa only [indicator,supportSyntax,formula,BFm.le,le,Fm.subst_and,Fm.subst_eq,
    LeanProofs.IPRA.PTm.subst_monus,ConciseIPRA.PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    using bounded_reflection (Γ := Γ) supportSyntax ![N,pw (base N) (exponent N),two]

theorem indicator_support (N : PTm n) (h : Γ ⊢[PRAAx] indicator N ≐ one) :
    Γ ⊢[PRAAx] prime (base N) ⋏ le one (exponent N) ⋏ (pw (base N) (exponent N) ≐ N) := by
  have valid := (indicator_iff N).iffMp h
  have primeBase := base_prime (Γ := Γ) N
  have v := val_eq_succ_pred_of_dvd primeBase.andE₁ (Common.pos_of_two_le valid.andE₁)
    (base_divides N valid.andE₁).andE₁
  exact .andI primeBase (.andI (Common.one_le_of_pos v) valid.andE₂)

theorem indicator_at_power (p j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] indicator (pw p j) ≐ one := by
  let N := pw p j
  have b := base_at_power p j hp hj
  have e : Γ ⊢[PRAAx] exponent N ≐ j :=
    (congrVal b (.eqRefl N)).eqTrans (val_pw j hp.andE₁)
  exact (indicator_iff N).iffMpr (.andI (le_trans hp.andE₁ (le_base_pw hj)) (congrPw b e))

theorem indicator_cases (N : PTm n) :
    Γ ⊢[PRAAx] (indicator N ≐ zero) ⋎ (indicator N ≐ one) :=
  bit_cases supportSyntax ![N,pw (base N) (exponent N),two]

theorem indicator_at_small (N : PTm n) (h : Γ ⊢[PRAAx] lt N two) :
    Γ ⊢[PRAAx] indicator N ≐ zero := by
  refine .orE (indicator_cases N) Prf.hyp0 ?_
  exact le_lt_absurd _ ((indicator_iff N).iffMp Prf.hyp0).andE₁ h.wk

#print axioms subst_base
#print axioms subst_exponent
#print axioms base_prime
#print axioms base_divides
#print axioms base_of_dvd_power
#print axioms base_at_power
#print axioms subst_indicator
#print axioms indicator_iff
#print axioms indicator_support
#print axioms indicator_at_power
#print axioms indicator_cases
#print axioms indicator_at_small

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerIndicator
