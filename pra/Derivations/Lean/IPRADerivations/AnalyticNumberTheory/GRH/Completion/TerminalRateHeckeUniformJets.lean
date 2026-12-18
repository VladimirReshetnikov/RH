import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatRows

/-! # Main jet price at the lower endpoint of each lift interval

Set every optional weight offset to zero. All marked places now have
one length, and all remaining places another. Their total price is a
sum of two explicit products and is independent of the inner index. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows

open_ipra
open LeanProofs.IPRA.SumTactics (sum_const_of)
open TerminalGainArchJetRowFold (subst_jet subst_data)
open TerminalGainArchScaledJet (jet)
open private read from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRowFold

variable {n : ℕ} {Γ : List (Fm PTm 1)}

def lengthAt (w j r z : PTm n) := monus (monus (liftWeight w j r+r) (num 5*r)) z

def jetPrice (u f b w j r z M L E V : PTm n) :=
  u*jet M L E V (lengthAt b j r z) + monus f u*jet M L E V (lengthAt w j r z)

ipra_subst lengthAt [subst_liftWeight]
ipra_subst jetPrice [subst_jet,subst_lengthAt]

theorem uniform_place (w r h z M L E V : PTm 1) :
    Γ ⊢[PRAAx] placeJets (weights w r zero) h (var 0) z M L E V ≐
      h * jet M L E V (monus (lower w r) z) := by
  apply sum_const_of
  ipra_enter [_hi] using [subst_data,subst_jet]
  ipra_scope i sh Δ shifting [z,M,L,E,V]
  let c := weights w r zero
  refine (read (Γ := Δ) (degrees c) M' L' E' V' (pairT z' (var 1)) i).eqTrans ?_
  ipra_rw [degree_at c i z' (var 1)] using [subst_jet]
  rw [inst2_vars]
  unfold c weights
  ipra_rw [add_zero] using [subst_jet]

theorem uniform_main (u f b w r z M L E V : PTm 1) :
    let j := succ (fstT (sndT (var 0 : PTm 1)))
    Γ ⊢[PRAAx] mainJets (weights b r zero) (weights w r zero) u f (var 0) z M L E V ≐
      jetPrice u f b w j r z M L E V :=
  congrAdd (uniform_place b r u z M L E V) (uniform_place w r (monus f u) z M L E V)

#print axioms uniform_main

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows
