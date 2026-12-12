import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodDegree

/-! Compute the list of prime-power blocks directly from the conductor.
Selection is the bounded inverse of prefix rank on prime divisors.
The exponent supplied to the block program is one less than the
maximal exponent, as its period is p times its scale. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

def primeSlot (i q : PTm n) := FilteredEnumeration.sel eB i (succ q) q
def primeList : PTm 2 := primeSlot (var 0) (var 1)
def powerList : PTm 2 := pred (val primeList (var 1))
def factorCount (q : PTm n) := rank eB (succ q) q

ipra_subst primeSlot [FilteredEnumeration.sel,LeanProofs.IPRA.Foundations.BoundedReflection.wit]
ipra_subst factorCount [rank]

theorem prime_read (i q : PTm n) : inst2 primeList i q = primeSlot i q := by
  simp [inst2,primeList,subst_primeSlot]

theorem power_read (i q : PTm n) : inst2 powerList i q = pred (val (inst2 primeList i q) q) := by
  simp [inst2,powerList]

theorem divisor_data (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] (isP p ≐ one) ⋏ dvd p q := by
  rw [inst2_e] at h
  refine .andI (.orE (isP_01 _) ?_ Prf.hyp0) ?_
  · exact .botE _ (h.wk.impE (mul_eq_zero_of_left Prf.hyp0))
  exact Valuation.eq_of_eqb_ne (.impI (h.wk.impE (mul_eq_zero_of_right Prf.hyp0)))

theorem divisor_one (h : Γ ⊢[PRAAx] neg (inst2 eB p q ≐ zero)) :
    Γ ⊢[PRAAx] inst2 eB p q ≐ one := by
  have t := divisor_data h
  rw [inst2_e]
  exact (congrMul t.andE₁ (eqb_of_eq t.andE₂)).eqTrans (one_mul _)

theorem prime_selected (hi : Γ ⊢[PRAAx] lt i (factorCount q)) :
    Γ ⊢[PRAAx] prime (inst2 primeList i q) := by
  rw [prime_read]
  exact prime_of_isP (divisor_data (sel_spec eB hi).andE₂.andE₁).andE₁

theorem maximal_block (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (factorCount q)) :
    Γ ⊢[PRAAx] let b := inst2 primeList i q
      let e := succ (inst2 powerList i q)
      prime b ⋏ dvd (pw b e) q ⋏ neg (dvd (pw b (succ e)) q) := by
  dsimp only
  have hp := prime_selected hi
  have hd : Γ ⊢[PRAAx] dvd (inst2 primeList i q) q := by
    rw [prime_read]
    exact (divisor_data (sel_spec eB hi).andE₂.andE₁).andE₂
  have pos := Common.pos_of_one_le hq
  rw [power_read]
  have he := val_eq_succ_pred_of_dvd hp.andE₁ pos hd
  refine .andI hp ?_
  ipra_rw [he.eqSymm] using [FactorVector.subst_dvd]
  exact .andI val_dvd (val_not_dvd hp.andE₁ pos)

theorem prime_floor (q : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (factorCount q)) ⟶
      le two (inst2 primeList (var 0) (Syn.shift q))) := by
  ipra_enter [hi] using [subst_factorCount]
  exact (prime_selected hi).andE₁

#print axioms maximal_block
#print axioms prime_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
