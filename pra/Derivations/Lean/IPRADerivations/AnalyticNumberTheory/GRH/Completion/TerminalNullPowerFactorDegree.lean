import IPRADerivations.Core.SumTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomial

/-! Removing one occurrence of a fixed direction lowers the total degree by one. -/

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
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

def decreaseAt (A B N v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift B) (var 0) + eqb (Syn.shift v) (var 0) ≐ entry (Syn.shift A) (var 0))
ipra_subst decreaseAt [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_eqb]

theorem decrease_at (A B N v t : PTm n)
    (h : Γ ⊢[PRAAx] decreaseAt A B N v) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] entry B t + eqb v t ≐ entry A t := by
  ipra_elim h at t with [ht] using [decreaseAt,subst_entry,subst_eqb]

theorem degree_decrease (A B N v : PTm n)
    (hv : Γ ⊢[PRAAx] lt v N) (h : Γ ⊢[PRAAx] decreaseAt A B N v) :
    Γ ⊢[PRAAx] totalDegree B N + one ≐ totalDegree A N := by
  have e : Γ ⊢[PRAAx] ap2 (sumF (dB (var 1))) N (pairT v one) ≐ one :=
    (sum_delta _ hv).eqTrans (.eqRefl _)
  refine (congrAdd (.eqRefl _) e.eqSymm).eqTrans ?_
  unfold totalDegree
  ipra_sum_lin on N [ht]
  rw [degree_body_at,degree_body_at,inst2_dB]
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,Common.mul_one_right] using [subst_eqb]
  exact h.allOpen.wk.impE ht

#print axioms decrease_at
#print axioms degree_decrease

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
