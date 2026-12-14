import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyBoundary

/-! Powers of homogeneous occurrence lists. The degree is carried separately,
so this identity also covers powers whose whole support overflows the jet. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open HeckeColengthResidueProductUnits (monic_residue_unit_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_list_power (p d U q F R S P V a k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S (wordLength d U) (degreeList d U q F P V a) k ≐
      degreeList d U q F (power p zero zero zero P k) (monicPower q F R S V k) (a*k) := by
  ipra_induct k using [subst_jetPower,subst_wordLength,subst_degreeList,subst_power,subst_monicPower]
  · ipra_rw [jet_power_zero,power_zero,monic_power_zero,mul_zero] using [subst_degreeList]
    exact (degree_list_unit _ _ _ _ _ _ _ hq hF hR).eqSymm
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_wordLength,subst_degreeList,
      subst_power,subst_monicPower]
    ipra_scope i sh Δ shifting [a]
    ipra_rw [jet_power_succ,power_succ,monic_power_succ,mul_succ a' i,ih] using [subst_degreeList,subst_jetMul]
    exact degree_list_product _ _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF

theorem monic_unit_power (q F R S k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicPower q F R S (unit (monicPacket q F R S)) k ≐ unit (monicPacket q F R S) := by
  ipra_induct k using [subst_monicPower,subst_unit,subst_monicPacket]
  · exact monic_power_zero _ _ _ _ _
  · ipra_step [ih] with [hq,hF,hR] using [subst_monicPower,subst_unit,subst_monicPacket]
    ipra_rw [monic_power_succ,ih] using [subst_monicMul]
    exact monic_residue_unit_square _ _ _ _ hq hF hR

theorem degree_list_power_unit (p d U q F R S P a k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let W := unit (monicPacket q F R S)
    Γ ⊢[PRAAx] jetPower q F R S (wordLength d U) (degreeList d U q F P W a) k ≐
      degreeList d U q F (power p zero zero zero P k) W (a*k) := by
  dsimp only
  refine (degree_list_power p _ _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  ipra_rw [monic_unit_power _ _ _ _ _ hq hF hR] using [subst_degreeList]

#print axioms degree_list_power
#print axioms monic_unit_power
#print axioms degree_list_power_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
