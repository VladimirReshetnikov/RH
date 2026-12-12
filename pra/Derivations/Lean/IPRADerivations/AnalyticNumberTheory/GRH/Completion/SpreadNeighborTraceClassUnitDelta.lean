import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassUnitSupport

/-! On a prime power the positive convolution row has support at 1
and the negative row at p. Keep the quotient readback explicit
to handle the prime case in which the second quotient is one. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open LeanProofs.IPRA.Combinatorics.Binomial (quo_of_eq)

theorem unit_term (m k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] (term true m q k one ≐ amount m k) ⋏ (term false m q k one ≐ zero) := by
  have v := unit_mu hq
  have u := quo_of_eq Common.one_pos ((one_mul (Γ := Γ) m).eqSymm)
  simp only [term,mu,Bool.false_eq_true,↓reduceIte]
  ipra_rw [sg_succ zero,eqb_of_eq (Euler.rem_one m),v.andE₁,v.andE₂,u] using [subst_amount]
  exact .andI (by ipra_ring) (by ipra_ring)

theorem prime_term (e k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q)) :
    let m := pw p (succ e)
    Γ ⊢[PRAAx] (term true m q k p ≐ zero) ⋏ (term false m q k p ≐ amount (pw p e) k) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have r := (pw_succ (Γ := Γ) p e).eqTrans (mul_comm _ _)
  have u := quo_of_eq pos r
  have v := prime_mu hp h
  have z := (Mobius.congrSg pos).eqTrans (sg_succ _)
  simp only [term,mu,Bool.false_eq_true,↓reduceIte]
  ipra_rw [z,eqb_of_eq (dvd_of_eq' pos r),v.andE₁,v.andE₂,u] using [subst_amount]
  exact .andI (by ipra_ring) (by ipra_ring)

theorem other_term (e k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q))
    (u : Γ ⊢[PRAAx] neg (d ≐ one)) (v : Γ ⊢[PRAAx] neg (d ≐ p)) :
    Γ ⊢[PRAAx] (term true (pw p e) q k d ≐ zero) ⋏ (term false (pw p e) q k d ≐ zero) := by
  simp only [term,mu,Bool.false_eq_true,↓reduceIte]
  ipra_rcases zero_or_succ d as t | t with [hp,h,u,v]
  · have z := (Mobius.congrSg t).eqTrans sg_zero
    ipra_rw [z]
    exact .andI (by ipra_ring) (by ipra_ring)
  ipra_rcases eq_or_ne (rem (pw p e) d) zero as w | w with [hp,h,u,v,t]
  · have z := square_mu hp h t w u v
    ipra_rw [z.andE₁,z.andE₂]
    exact .andI (by ipra_ring) (by ipra_ring)
  ipra_rw [eqb_of_ne w]
  exact .andI (by ipra_ring) (by ipra_ring)

theorem term_delta (e k d : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q)) :
    let m := pw p (succ e)
    Γ ⊢[PRAAx] (term true m q k d ≐ eqb one d * amount m k) ⋏
      (term false m q k d ≐ eqb p d * amount (pw p e) k) := by
  have ne : Γ ⊢[PRAAx] neg (p ≐ one) := .impI (not_succ_le_self one _
    (le_congr (.eqRefl _) Prf.hyp0 hp.andE₁.wk))
  dsimp only
  ipra_rcases eq_or_ne d one as u | u with [hp,h,ne]
  · ipra_rw [u,eqb_of_eq (.eqRefl one),eqb_of_ne ne,one_mul,zero_mul] using [subst_term]
    exact unit_term _ _ (le_trans (le_trans Common.one_le_two hp.andE₁) (Order.le_of_lt_succ h))
  ipra_rcases eq_or_ne d p as v | v with [hp,h,ne,u]
  · ipra_rw [v,eqb_of_ne (Order.ne_symm ne),eqb_of_eq (.eqRefl p),one_mul,zero_mul] using [subst_term]
    exact prime_term e k hp h
  ipra_rw [eqb_of_ne (Order.ne_symm u),eqb_of_ne (Order.ne_symm v),zero_mul,zero_mul]
  exact other_term (succ e) k hp h u v

#print axioms term_delta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
