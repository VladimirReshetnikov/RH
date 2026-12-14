import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

/-! Split the local numerator including its arbitrary integral coefficient in the same monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1410000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The input coefficient A contains the integral part of one term,
including the unit which changes the parameter's D-th power to p. -/
def localNumerator (q F R S p D d L X A : PTm n) :=
  monicMul q F R S (monicPower q F R S X (rootHeight p D d L)) A
ipra_subst localNumerator [subst_monicMul,subst_monicPower,subst_rootHeight]

def localRemainder (q F R S p D d L X U A : PTm n) :=
  monicMul q F R S (monicMul q F R S (monicPower q F R S U (rootOrder p D d L))
    (monicPower q F R S X (tailHeight p D d L))) A
ipra_subst localRemainder [subst_monicMul,subst_monicPower,subst_rootOrder,subst_tailHeight]

theorem twist_numerator (q F R S p D d L X U A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U) :
    Γ ⊢[PRAAx] monicMul q F R S (monicPower q F R S X (twistHeight D))
        (localNumerator q F R S p D d L X A) ≐
      scalarVector q F (pw p (rootOrder p D d L)) (localRemainder q F R S p D d L X U A) := by
  refine (monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (product_congr _ _ _ (twist_power _ _ _ _ _ _ _ _ _ _ hq hF hR hD root) (.eqRefl _)).eqTrans
    (monic_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq))

#print axioms twist_numerator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
