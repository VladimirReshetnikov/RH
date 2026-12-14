import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetAdd

/-! Move the two exponents of a binomial summand independently in the finite series algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetPair (q F R S N A B i j : PTm n) :=
  jetMul q F R S N (jetPower q F R S N A i) (jetPower q F R S N B j)
ipra_subst jetPair [subst_jetMul,subst_jetPower]

theorem jet_pair_first (q F R S N A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetPair q F R S N A B i j) A ≐
      jetPair q F R S N A B (succ i) j := by
  unfold jetPair
  ipra_rw [jet_power_succ] using [subst_jetMul]
  refine (jet_mul_assoc q F R S N _ _ _ hq hF hR).eqTrans
    (Prf.eqTrans ?_ (jet_mul_assoc q F R S N _ _ _ hq hF hR).eqSymm)
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ A (le_trans Common.one_le_two hq) hF)

theorem jet_pair_second (q F R S N A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetPair q F R S N A B i j) B ≐
      jetPair q F R S N A B i (succ j) := by
  unfold jetPair
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_power_succ _ _ _ _ _ _ _).eqSymm

theorem jet_pair_initial (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetPair q F R S N A B zero zero) ≐ jetUnit q F R S N := by
  unfold jetPair
  refine (jet_scale_congr q F N (.eqRefl _) ?_).eqTrans (jet_unit_one _ _ _ _ _ hq hF hR)
  exact (jet_mul_congr _ _ _ _ _ (jet_power_zero _ _ _ _ _ _) (jet_power_zero _ _ _ _ _ _)).eqTrans
    (jet_unit_square _ _ _ _ _ hq hF hR)

#print axioms jet_pair_first
#print axioms jet_pair_second
#print axioms jet_pair_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
