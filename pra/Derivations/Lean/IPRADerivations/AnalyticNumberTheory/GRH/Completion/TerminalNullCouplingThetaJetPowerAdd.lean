import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetPower

/-! The constant unit fixes each power of a finite table, so the usual
addition law for exponents holds even at exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_power_unit (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N) (jetPower q F R S N A m) ≐
      jetPower q F R S N A m := by
  ipra_induct m using [subst_jetMul,subst_jetUnit,subst_jetPower]
  · ipra_rw [jet_power_zero] using [subst_jetMul]
    exact jet_unit_square q F R S N hq hF hR
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetMul,subst_jetUnit,subst_jetPower]
    ipra_rw [jet_power_succ] using [subst_jetMul]
    exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (jet_mul_congr _ _ _ _ _ ih (.eqRefl _))

theorem jet_power_add (q F R S N A i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N A (i+j) ≐
      jetMul q F R S N (jetPower q F R S N A i) (jetPower q F R S N A j) := by
  ipra_induct j using [subst_jetPower,subst_jetMul]
  · ipra_rw [add_zero,jet_power_zero] using [subst_jetPower,subst_jetMul]
    exact (jet_power_unit _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_jetMul]
    ipra_rw [add_succ,jet_power_succ,jet_power_succ,ih] using [subst_jetPower,subst_jetMul]
    exact jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR

#print axioms jet_power_unit
#print axioms jet_power_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
