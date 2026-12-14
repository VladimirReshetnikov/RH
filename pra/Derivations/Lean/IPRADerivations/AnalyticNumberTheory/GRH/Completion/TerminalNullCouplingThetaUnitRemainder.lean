import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMulPower

/-! Pair the unit supplied by complete blocks with part of the inverse power.

No reduction law for an arbitrary vector is required. All surviving
factors are powers, on which the unit acts exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_power_congr (q F R S : PTm n) {A B i j : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] monicPower q F R S A i ≐ monicPower q F R S B j := by
  ipra_rw [h,e] using [subst_monicPower]

theorem unit_pair_power (q F R S U V t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] monicMul q F R S U V ≐ unit (monicPacket q F R S)) :
    let P := monicPower q F R S
    Γ ⊢[PRAAx] monicMul q F R S (P U t) (P V t) ≐ unit (monicPacket q F R S) :=
  (mul_power q F R S U V t hq hF hR).eqSymm.eqTrans
    ((monic_power_congr _ _ _ _ inv (.eqRefl _)).eqTrans (monic_unit_power _ _ _ _ _ hq hF hR))

theorem unit_remainder (q F R S U V d t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] monicMul q F R S U V ≐ unit (monicPacket q F R S))
    (ht : Γ ⊢[PRAAx] le t d) :
    let P := monicPower q F R S
    Γ ⊢[PRAAx] monicMul q F R S (P V d) (P U t) ≐ P V (monus d t) := by
  intro P
  have pair := unit_pair_power q F R S U V t hq hF hR inv
  have split := (monic_power_congr q F R S (.eqRefl V) (eq_add_of_le ht)).eqTrans
    (monic_power_add _ _ _ _ _ _ _ hq hF hR)
  refine (monic_raw_product_vector_comm q F R S _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  refine (product_congr _ _ _ (.eqRefl _) split).eqTrans ?_
  refine (monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (product_congr _ _ _ pair (.eqRefl _)).eqTrans (monic_power_unit _ _ _ _ _ _ hq hF hR)

#print axioms monic_power_congr
#print axioms unit_pair_power
#print axioms unit_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
