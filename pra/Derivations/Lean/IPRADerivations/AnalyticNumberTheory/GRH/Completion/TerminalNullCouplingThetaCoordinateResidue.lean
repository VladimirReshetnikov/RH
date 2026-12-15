import IPRADerivations.Algebra.FiniteSeries.ProjectedCoordinateLeading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaResidueEquation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.FiniteSeries.CoordinateMapLeading

/-! # Test the original action in the truncated residue algebra

Only test the residue up through degree I+1, and only if it is
visible. Neither the inverse series nor the transferred action
occurs in this test. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries (actionResidue)

theorem coordinate_residue (q p D I R S U V d E f B : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (row : Γ ⊢[PRAAx] actionResidue p I (succ d) f B) :
    Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶
      scalarVector p I one (entry (coordinateAction q D R S d E f) (succ I)) ≐ scalarVector p I one B := by
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,_,lo,_,dim,hR,_,_,_⟩
  exact projected_coordinate_leading q p D I R S d E f B hp hq lo
    (le_trans Common.one_le_two dim) hR hom hd he row

#print axioms coordinate_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
