import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinPower

/-! Separate the local parameter from the error in every power of
the correction term, including the constant coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mul_power (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let P := monicPower q F R S
    let mul := monicMul q F R S
    Γ ⊢[PRAAx] P (mul A B) m ≐ mul (P A m) (P B m) := by
  dsimp only
  ipra_induct m using [subst_monicMul,subst_monicPower]
  · ipra_rw [monic_power_zero,monic_power_zero,monic_power_zero] using [subst_monicMul]
    exact (monic_residue_unit_square q F R S hq hF hR).eqSymm
  · ipra_step [ih] with [hq,hF,hR] using [subst_monicMul,subst_monicPower]
    ipra_rw [monic_power_succ,monic_power_succ,monic_power_succ,ih] using [subst_monicMul]
    exact shuffle _ _ _ _ _ _ _ _ hq hF hR

theorem power_power (q F R S X I m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let P := monicPower q F R S
    Γ ⊢[PRAAx] P (P X I) m ≐ P X (I*m) := by
  dsimp only
  ipra_induct m using [subst_monicPower]
  · ipra_rw [mul_zero,monic_power_zero,monic_power_zero] using [subst_monicPower]
  · ipra_step [ih] with [hq,hF,hR] using [subst_monicPower]
    ipra_rw [mul_succ,monic_power_succ,ih] using [subst_monicPower,subst_monicMul]
    exact (monic_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm

theorem error_power (q F R S X I E m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let P := monicPower q F R S
    let mul := monicMul q F R S
    Γ ⊢[PRAAx] P (mul (P X I) E) m ≐ mul (P X (I*m)) (P E m) :=
  (mul_power q F R S _ E m hq hF hR).eqTrans
    (product_congr _ _ _ (power_power q F R S X I m hq hF hR) (.eqRefl _))

#print axioms mul_power
#print axioms power_power
#print axioms error_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
