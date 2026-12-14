import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum

/-! Multiplication by either factor advances its exponent in the
binomial expansion. The scaled initial pair is the packed unit. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open private scalar_unit_one from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerPair (q F R S A B i j : PTm n) :=
  monicMul q F R S (monicPower q F R S A i) (monicPower q F R S B j)
ipra_subst powerPair [subst_monicMul,subst_monicPower]

theorem pair_first (q F R S A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicMul q F R S (powerPair q F R S A B i j) A ≐ powerPair q F R S A B (succ i) j := by
  unfold powerPair
  ipra_rw [monic_power_succ] using [subst_monicMul]
  refine (monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR).eqTrans
    (Prf.eqTrans ?_ (monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR).eqSymm)
  exact product_congr _ _ _ (.eqRefl _)
    (monic_raw_product_vector_comm q F R S _ A (le_trans Common.one_le_two hq) hF)

theorem pair_second (q F R S A B i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicMul q F R S (powerPair q F R S A B i j) B ≐ powerPair q F R S A B i (succ j) := by
  unfold powerPair
  ipra_rw [monic_power_succ] using [subst_monicMul]
  exact monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR

theorem pair_initial (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] scalarVector q F one (powerPair q F R S A B zero zero) ≐ unit (monicPacket q F R S) := by
  unfold powerPair
  ipra_rw [monic_power_zero q F R S A,monic_power_unit q F R S B zero hq hF hR,monic_power_zero]
    using [subst_scalarVector,subst_monicMul]
  let C := monicProductWord q F R
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F C S
  have e := scalar_unit_one (monicPacket q F R S)
    (raw_packet_modulus_positive q F C S (le_trans Common.one_le_two hq))
  unfold monicPacket at e
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] at e using [subst_scalarVector,subst_unit]
  exact e

#print axioms subst_powerPair
#print axioms pair_first
#print axioms pair_second
#print axioms pair_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
