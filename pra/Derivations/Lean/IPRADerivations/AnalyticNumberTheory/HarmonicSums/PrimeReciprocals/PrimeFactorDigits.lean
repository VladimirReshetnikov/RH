import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.AnalyticNumberTheory.Primes.Counting.ChebyshevPi
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.Core.OrderTactics

/-! # Dyadic exponents in a prime factorization

The sum of the ceiling binary logarithms of the prime factors of D,
with multiplicities and any cutoff, is at most twice a dyadic
exponent for D. At a prime p the rounded power is at most 2p ≤ p². -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorVector

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_double)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open ChebyshevPi (exp_le_of_pw_le)
open Valuation (val isP isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digitBody : PTm 2 := binaryLength (var 0)*(isP (var 0)*val (var 0) (var 1))

def digits (N D : PTm n) := ap2 (sumF digitBody) N D

ipra_subst digits

theorem digits_succ (i D : PTm n) :
    Γ ⊢[PRAAx] digits (succ i) D ≐ digits i D+binaryLength i*(isP i*val i D) := by
  have h := sum_succ (Γ := Γ) digitBody i D
  unfold digitBody at h
  rw [PTm.subst_mul,PTm.subst_mul,subst_isP,subst_val,
    Analysis.GaussianRootSchedule.subst_binaryLength] at h
  exact h

private theorem local_bound (i e : PTm n) :
    let a := isP i*e
    Γ ⊢[PRAAx] le (pw two (binaryLength i*a)) (pw i a*pw i a) := by
  intro a
  ipra_cases (isP_01 i) as [off,on]
  · have eq := mul_eq_zero_of_left (b := e) off
    ipra_rw [eq,mul_zero,pw_zero,pw_zero] using [a,pw]
    ipra_le!
  · have twoI := (prime_of_isP on).andE₁
    have up := binary_length_double i (le_trans Common.one_le_two twoI)
    have sq := le_trans up (mul_le_mul_right i twoI)
    exact le_congr (pw_pow two _ _) (pw_mul_bases i i a) (pw_le_pw a sq)

theorem digits_power (N D : PTm n) :
    Γ ⊢[PRAAx] le (pw two (digits N D)) (R N D*R N D) := by
  ipra_induct N (le_QF _ _) using [subst_digits,subst_R,pw]
  · have a := (congrAp2 (Γ := Γ) powF (sum_zero digitBody D) (.eqRefl two)).eqTrans (pw_zero two)
    have b := (congrMul (Γ := Γ) (prod_zero fB D) (prod_zero fB D)).eqTrans (one_mul one)
    exact le_congr a.eqSymm b.eqSymm (le_refl one)
  ipra_step [ih] using [subst_digits,subst_R,pw]
  ipra_scope i sh Δ shifting [D]
  change Δ ⊢[PRAAx] le (pw two (digits i D')) (R i D'*R i D') at ih
  have low := Common.mul_le_mul ih (local_bound i (val i D'))
  exact le_congr ((pw_add _ _ _).eqSymm.eqTrans
    (congrAp2 powF (digits_succ i D').eqSymm (.eqRefl two)))
    ((by ipra_ring : Δ ⊢[PRAAx] _ ≐ (R i D'*pw i (isP i*val i D'))*
      (R i D'*pw i (isP i*val i D'))).eqTrans (congrMul (R_succ i D').eqSymm (R_succ i D').eqSymm)) low

theorem digits_bound (N D B : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] le D (pw two B)) :
    Γ ⊢[PRAAx] le (digits N D) (B+B) := by
  have div := (inv_all (N := N) (Common.pos_of_one_le hd)).andE₁
  have small := le_trans (dvd_le' (R_pos N D) div (Common.pos_of_one_le hd)) hb
  exact exp_le_of_pw_le (le_trans (digits_power N D)
    (le_congr (.eqRefl _) (pw_add two B B).eqSymm (Common.mul_le_mul small small)))

#print axioms digits_bound

end LeanProofs.IPRA.AnalyticNumberTheory.FactorVector
