import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketNilpotence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.Algebra.FiniteSeries.GeometricInverse
import IPRADerivations.Algebra.FiniteSeries.ProjectedInverse

/-! # Reduction of the two inverses

An inverse of 1 − N reduces to the unit if N reduces to zero.
Halving a coefficient at odd precision reduces to halving its
projection. Both statements allow arbitrary coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open HeckeColengthResidueSums (scalarVector)
open TerminalRowMultiplicity (digitRows)
open HeckeColengthResidueAdd (sumVector)
open ModularArithmetic (halfUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_normalize (q p D I R S U V A : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector q D one A) ≐ scalarVector p I one A := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,_,hi,_,_,_,_,_⟩
  exact project_normalized_vector q p D I A (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hq) div hi

theorem project_inverse_action (q p D I R S U V N G A : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (z : Γ ⊢[PRAAx] scalarVector p I one N ≐ digitRows p I zero)
    (gi : Γ ⊢[PRAAx] sumVector q D (unit (monicPacket q D R S)) (monicMul q D R S N G) ≐ G) :
    Γ ⊢[PRAAx] scalarVector p I one (monicMul q D R S G A) ≐ scalarVector p I one A := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,_,hR,low,_,_⟩
  exact project_geometric_action q D R S p I zero zero N G A hp lo
    (pw_one_le (le_trans Common.one_le_two hp) I)
    (projection_hom p q D I R S zero hp hq div lo hi hR low) z gi

theorem project_half (q p D I R S U V A : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (oddq : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector q D (halfUnit q) A) ≐
      scalarVector p I (halfUnit p) (scalarVector p I one A) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,_,hi,_,_,_,_,_⟩
  exact project_half_scale q p D I A (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hq) div hi odd oddq

#print axioms project_normalize
#print axioms project_inverse_action
#print axioms project_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
