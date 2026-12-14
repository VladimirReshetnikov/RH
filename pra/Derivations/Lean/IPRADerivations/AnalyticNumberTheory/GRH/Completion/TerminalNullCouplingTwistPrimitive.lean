import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistIteration
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingUnitObstacle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorQuotient

/-! The twist is primitive in every monic realization of the parameter relation with a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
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

/-- If X^D is p times a unit modulo a multiple of p² then X^(D−1)
has a prime-to-p coordinate. No choice of a special basis is required. -/
theorem twist_primitive (q F R S p D X U V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] dvd (p*p) q) (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U)
    (inv : Γ ⊢[PRAAx] monicMul q F R S U V ≐ unit (monicPacket q F R S)) :
    Γ ⊢[PRAAx] primitiveVector p F (monicPower q F R S X (twistHeight D)) := by
  unfold primitiveVector neg
  ipra_enter [h] with [hp,hq,hF,hR,hd,hD,root,inv]
  have e := power_of_imprimitive q F R S p X (twistHeight D) hp hq hF hR
    (.impI (Prf.hyp0.impE h.wk))
  have start := twist_start q F R S p D X U V _ hq hF hR hD root inv e
  have bad := monic_twist_obstruction q F R S p D X _ U hq hF hR start root
  exact (monic_unit_obstacle q F R S p _ hp hq hF hR hd).impE bad

#print axioms twist_primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
