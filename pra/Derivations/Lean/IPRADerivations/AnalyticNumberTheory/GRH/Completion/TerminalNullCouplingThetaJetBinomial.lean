import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetPartial

/-! Binomial expansion of an arbitrary power at all retained degrees of two series. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self' pascal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_next_row (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetRow q F R S N A B m (succ m)) (jetAdd q F N A B) ≐
      jetRow q F R S N A B (succ m) (succ (succ m)) := by
  refine (jet_partial_row q F R S N A B m m hq hF hR (le_refl _)).eqTrans ?_
  exact (jet_add_congr _ _ _ (.eqRefl _) (jet_pascal_last q F R S N A B m hq hF hR).eqSymm).eqTrans
    (jet_row_succ _ _ _ _ _ _ _ _ _).eqSymm

theorem jet_binomial (q F R S N A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetAdd q F N A B) m ≐ jetRow q F R S N A B m (succ m) := by
  ipra_induct m using [subst_jetPower,subst_jetAdd,subst_jetRow]
  · refine (jet_power_zero _ _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
    refine (jet_row_one _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
    unfold jetCell
    ipra_rw [binom_zero',monus_zero] using [subst_jetScale,subst_jetPair]
    exact jet_pair_initial _ _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_jetAdd,subst_jetRow]
    refine (jet_power_succ _ _ _ _ _ _ _).eqTrans ?_
    exact (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans (jet_next_row _ _ _ _ _ _ _ _ hq hF hR)

#print axioms jet_next_row
#print axioms jet_binomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
