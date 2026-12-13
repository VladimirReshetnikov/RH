import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussConverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceWorst

/-! One integer divisibility test on a monic multiple certifies both lists of recurrence prices. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalPolynomialProductGaussianEmbedding (product)
open TerminalIndexedHomogeneous (prices)
open TerminalPrimeRecurrence (divides pays_iff)
open TerminalLatticeSample.Pairing (monic)
open TerminalLatticeBlocks (ascending)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p a b C D m d : PTm n)

def multiple :=
  let P := normalized C m
  let R := normalized D d
  let k := place p a b P R m d
  divides p (entry (product P R m d) k) a b k

theorem both (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (multiple p a b C D m d)
      (prices p a b C m ⋏ prices p a b D d) := by
  let P := normalized C m
  let R := normalized D d
  let k := place p a b P R m d
  have f := unit p (ascending C m) m hp
  have g := unit p (ascending D d) d hp
  have e := pays_iff p (entry (product P R m d) k) a b k hp
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp,f,g,e]
    have x := factors_of_test p a b P R m d hp f g (e.iffMpr h)
    exact .andI (of_paid _ _ _ _ _ hp x.andE₁) (of_paid _ _ _ _ _ hp x.andE₂)
  · ipra_enter [h] with [hp,f,g,e]
    exact e.iffMp ((single p a b P R m d hp f g).iffMpr
      (all_product p a b P R m d hp
        (to_paid _ _ _ _ _ hp h.andE₁) (to_paid _ _ _ _ _ hp h.andE₂)))

theorem square (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (multiple p a b C C m m) (prices p a b C m) := by
  have e := both p a b C C m m hp
  exact .andI (.impI (e.wk.iffMp .hyp0).andE₁) (.impI (e.wk.iffMpr (.andI .hyp0 .hyp0)))

theorem both_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (let v := var 0; let s := var 1; let t := var 2; let U := var 3; let V := var 4
     let r := var 5; let q := var 6
     prime v ⟶ Fm.iff (multiple v s t U V r q) (prices v s t U r ⋏ prices v s t V q)) := by
  apply closeUniv
  ipra_enter [hp]
  exact both _ _ _ _ _ _ _ hp

#print axioms both
#print axioms square
#print axioms both_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
