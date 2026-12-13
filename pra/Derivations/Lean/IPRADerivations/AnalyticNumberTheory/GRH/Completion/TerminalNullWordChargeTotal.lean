import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPure

/-! A list of charged words fits in the common radix as soon as its
total degree does. Every prefix then accumulates the exact same charges. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalFillingKronecker (totalDegree)

def pricedList (d N C X B A m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    pricedWord (Syn.shift d) (Syn.shift N) (Syn.shift C)
      (entry (Syn.shift X) (var 0)) (entry (Syn.shift B) (var 0)) (entry (Syn.shift A) (var 0)))
ipra_subst pricedList [Syn.subst_shift,Syn.shift_subst,subst_pricedWord,subst_entry]

theorem priced_at (d N C X B A m i : PTm n)
    (h : Γ ⊢[PRAAx] pricedList d N C X B A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] pricedWord d N C (entry X i) (entry B i) (entry A i) := by
  ipra_elim h at i with [hi] using [pricedList,subst_pricedWord,subst_entry]

theorem priced_total (d N C X B A m : PTm n)
    (h : Γ ⊢[PRAAx] pricedList d N C X B A m)
    (room : Γ ⊢[PRAAx] le (totalDegree B m) d) :
    Γ ⊢[PRAAx] pricedWord d N C (totalDegree X m) (totalDegree B m) (totalDegree A m) := by
  ipra_induct_upto m (by unfold pricedWord MinorSubst.degreeWord; exact ⟨⟨trivial,trivial⟩,trivial⟩)
    using [subst_pricedWord,totalDegree]
  · ipra_rw [degree_zero,degree_zero,degree_zero] using [subst_pricedWord]
    exact priced_zero _ _ _
  · ipra_step [ih,hi] with [h,room] using [subst_pricedWord,subst_pricedList,totalDegree]
    have small := le_trans (degree_mono _ _ _ hi) room
    ipra_rw [degree_succ,degree_succ,degree_succ] using [subst_pricedWord]
    exact priced_add _ _ _ _ _ _ _ _ _ ih (priced_at _ _ _ _ _ _ _ _ h hi)
      (le_congr (degree_succ _ _) (.eqRefl _) small)

#print axioms priced_at
#print axioms priced_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
