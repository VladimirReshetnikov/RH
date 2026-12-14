import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPrimitive

/-! At every positive degree the double-precision modulus is already divisible by p². -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector scalarVector subst_scalarVector)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem double_precision (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le two (pw p (d+d)) ⋏ dvd (p*p) (pw p (d+d)) := by
  have e := WeightedMangoldt.pw_dvd_pw hp.andE₁ (Common.add_le_add hd hd)
  ipra_rw [pw_add p one one,pw_one p] at e using [FactorVector.subst_dvd]
  exact .andI (le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right _ _)))) e

theorem parameter_primitive (p d F R S D X U V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] monicPower (pw p (d+d)) F R S X D ≐ scalarVector (pw p (d+d)) F p U)
    (inv : Γ ⊢[PRAAx] monicMul (pw p (d+d)) F R S U V ≐ unit (monicPacket (pw p (d+d)) F R S)) :
    Γ ⊢[PRAAx] primitiveVector p F (monicPower (pw p (d+d)) F R S X (twistHeight D)) := by
  have e := double_precision p d hp hd
  exact twist_primitive _ _ _ _ _ _ _ _ _ hp e.andE₁ hF hR e.andE₂ hD root inv

#print axioms double_precision
#print axioms parameter_primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
