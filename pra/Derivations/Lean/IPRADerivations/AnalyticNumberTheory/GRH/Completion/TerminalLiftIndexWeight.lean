import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftIndexScan

/-! Pass from unweighted integer exponents at primes to the signed
scan. Composite slots cost nothing. Only the actual level and the
positive primes below X need nonzero allowances. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftIndexWeight

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open DecayScheduleHarmonic (log_num_le_cutoff)
open Harmonic (S hB S_at_succ)
open HarmonicChebyshev (S_mono)
open Primes (prime)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open TerminalGainFold (weighted)
open TerminalGainWeight (log)
open TerminalLiftIndexScan (row)
open Valuation (isP isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localCap (e : ZB) (N X U E p x : PTm n) :=
  let a := inst2 e.pos p x
  let b := inst2 e.neg p x
  prime p ⟶ ((p ≐ N) ⟶ le a (b+E)) ⋏
    (neg (p ≐ N) ⟶ (lt p X ⟶ le a (b+quo U p)) ⋏ (le X p ⟶ le a b))

ipra_subst localCap [Fermat.subst_prime]

private theorem harmonic (p U : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] S p U ≐ S (pred p) U+quo U p := by
  have eq := prime_eq_succ_pred hp
  exact (congrAp2 (sumF hB) eq (.eqRefl U)).eqTrans
    ((S_at_succ (pred p) U).eqTrans (congrAdd (.eqRefl _) (congrAp2 quoF (.eqRefl U) eq.eqSymm)))

theorem charge (e : ZB) (w : PTm 2) (N X U E K T p x M L : PTm n)
    (hN : Γ ⊢[PRAAx] le N (pw two K)) (hX : Γ ⊢[PRAAx] le X (pw two T))
    (read : Γ ⊢[PRAAx] inst2 w p x ≐ log M L p)
    (h : Γ ⊢[PRAAx] localCap e N X U E p x) :
    Γ ⊢[PRAAx] row (weighted e w) N X U (K*fact L*E) (T*fact L) p x := by
  simp only [row,weighted,inst2_mul]
  ipra_rw [read] using [TerminalGainWeight.subst_log,S]
  unfold TerminalGainWeight.log
  have mono : Γ ⊢[PRAAx] le (S (pred p) U) (S p U) :=
    S_mono U (le_congr ((monus_succ p zero).eqTrans (congrPred (monus_zero p))) (.eqRefl _)
      (Common.monus_le_self p one))
  ipra_rcases isP_01 p as hz | hi with *
  · ipra_rw [hz]
    exact .andI (by ipra_le! with [mul_le_mul_left (T*fact L) mono]) (.impI (by ipra_le!))
  ipra_rw [hi,one_mul (logNum M (fact L) p)]
  have hp := prime_of_isP hi
  have c := h.impE hp
  have eq := harmonic p U hp
  ipra_rcases eq_or_ne p N as hit | miss with *
  · have cap := c.andE₁.impE hit
    have small := log_num_le_cutoff M (fact L) p K (le_congr hit.eqSymm (.eqRefl _) hN)
    ipra_rw [eqb_of_eq hit]
    have cost := mul_le_mul_right (logNum M (fact L) p) cap
    exact .andI (by ipra_le! with [cost,mul_le_mul_left E small,mul_le_mul_left (T*fact L) mono])
      (.impI (by ipra_le! with [cost.wk, (mul_le_mul_left E small).wk]))
  have off := c.andE₂.impE miss
  ipra_rw [eqb_of_ne miss]
  refine .andI ?_ (.impI (by
    have tail := off.andE₂.wk.impE Prf.hyp0
    ipra_le! with [mul_le_mul_right (logNum M (fact L) p) tail]))
  ipra_rcases lt_or_le p X as short | late with *
  · have cap := off.andE₁.impE short
    have small := log_num_le_cutoff M (fact L) p T (le_trans (le_of_lt short) hX)
    ipra_rw [eq]
    ipra_le! with [mul_le_mul_right (logNum M (fact L) p) cap,mul_le_mul_left (quo U p) small]
  · have tail := off.andE₂.impE late
    ipra_le! with [mul_le_mul_right (logNum M (fact L) p) tail,mul_le_mul_left (T*fact L) mono]

#print axioms charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftIndexWeight
