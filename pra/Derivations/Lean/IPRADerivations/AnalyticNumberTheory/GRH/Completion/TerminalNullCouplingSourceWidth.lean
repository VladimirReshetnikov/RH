import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftBandProof

/-! Every degree word lies in the intrinsic radix range. An approximation there suffices on every comparison grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The radix width is intrinsic to the source, even if the later
coefficient comparison uses a larger grid. -/
def sourceWidth (a : FamilyNetwork n) (b d : PTm n) :=
  pw (succ d) (volume a.Q b a.m)

theorem represents_on_grid {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1) (s : SourceTerms)
    (b D d J : PTm 1) (G : PTm 2)
    (h : Δ ⊢[PRAAx] s.represents a b D d (sourceWidth a b d) G) :
    Δ ⊢[PRAAx] s.represents a b D d J G := by
  ipra_enter [_hj,w]
  refine (h.allOpen.wk.wk.impE ?_).impE w
  rw [← MinorLift.substitute_slot]
  simp only [sourceWidth,inst1,pw,subst_ap2,PTm.subst_succ]
  exact degree_word_index _ _ _ _ w

#print axioms represents_on_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
