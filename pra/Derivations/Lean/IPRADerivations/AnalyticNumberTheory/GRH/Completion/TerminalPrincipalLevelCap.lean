import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiSplitTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalSharp
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalSplit

/-! # The uniform principal bound for twists at the ordinary level

All primes below eleven split, since they divide 18480. The parity
bound for the remaining rows gives the coefficient 216/107. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra

open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open Primes (prime)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem prime_dvd_level (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] le p (num 10)) :
    Γ ⊢[PRAAx] dvd p (num 18480) := by
  let a : PTm n := num 18480
  have cert : Γ ⊢[PRAAx] (a*a)*(a*a) ≐ fact (num 10)*(num 2420*num 2420*num 5488) := by
    ipra_rw [fact_succ (num 9) zero, fact_succ (num 8) zero, fact_succ (num 7) zero,
      fact_succ (num 6) zero, fact_succ (num 5) zero, fact_succ (num 4) zero,
      fact_succ (num 3) zero, fact_succ two zero, fact_succ one zero, fact_succ zero zero,
      fact_zero zero]
    unfold a
    ipra_ring
  have pos := Common.pos_of_two_le hp.andE₁
  have div := dvd_congr_left pos.eqSymm (Primes.dvd_fact (le_congr pos (.eqRefl _) small))
  have h := dvd_trans_all div (dvd_of_multiple cert)
  have sq : Γ ⊢[PRAAx] dvd p (a*a) := .orE (euclid_lemma_at hp h) .hyp0 .hyp0
  exact .orE (euclid_lemma_at hp sq) .hyp0 .hyp0

theorem principal_level_cap (z : SourceData) (y c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (hd : Γ ⊢[PRAAx] prime (scalarAt z.twist y))
    (cls : Γ ⊢[PRAAx] rem (scalarAt z.twist y) (num 8) ≐ num 7)
    (div : Γ ⊢[PRAAx] dvd (num 18480) (two*(scalarAt z.twist y+one))) :
    Γ ⊢[PRAAx] le (num 107*p*inst2 (principal z) p y)
      (num 216*fact (scalarAt z.far y)*c*(scalarAt z.near y*scalarAt z.base y)) := by
  have step : Γ ⊢[PRAAx] monus (num 11) one ≐ num 10 := by
    have split := eq_add_of_le (by ipra_le! : Γ ⊢[PRAAx] le one (num 11))
    ipra_lc -natEq split
  ipra_cases (lt_or_le (num 10) p) as [above,low] with [hp,hq,read,hd,cls,div,step]
  · let F := fact (scalarAt z.far y)*c*(scalarAt z.near y*scalarAt z.base y)
    have gain := principal_parity_at z p y c hp.andE₁ hq read
    have eq := parity_uniform p (inst2 (principal z) p y) F (num 11) (by ipra_le!) above
      (le_congr (.eqRefl _) (by unfold F; ipra_ring) gain)
    ipra_rw [step] at eq
    apply Common.mul_cancel_le (by ipra_le! : _ ⊢[PRAAx] le one (num 120))
    ipra_le [F] 107*sl eq + 26*𝔞 F
  have hit := JacobiCharacter.split_of_dvd_twice hd cls hp (dvd_trans_all (prime_dvd_level hp low) div)
  have z0 := (zero_at_split z p y hp.andE₁ (.impI (succ_ne_zero (hit.wk.eqSymm.eqTrans Prf.hyp0)))).andE₁
  ipra_rw [z0]
  ipra_le!

#print axioms prime_dvd_level
#print axioms principal_level_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
