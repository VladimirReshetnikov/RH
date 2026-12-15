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

def actionResidue (p I N f B : PTm n) :=
  lt (succ I) N ⟶ jetVanish p I N (projectJet p I N f) (succ I) ⋏
    scalarVector p I one (entry f (succ I)) ≐ scalarVector p I one B

theorem coordinate_residue (q p D I R S U V d E f B : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (row : Γ ⊢[PRAAx] actionResidue p I (succ d) f B) :
    Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶
      scalarVector p I one (entry (coordinateAction q D R S d E f) (succ I)) ≐ scalarVector p I one B := by
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,_,lo,_,dim,hR,_,_,_⟩
  have hD := le_trans Common.one_le_two dim
  have pos := le_trans Common.one_le_two hp
  have hr : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le pos I
  refine .impI ?_
  have hi : lt (succ I) (succ d) :: Γ ⊢[PRAAx] lt (succ I) (succ d) := .hyp0
  have data := row.wk.impE hi
  let b := entry (projectJet p I (succ d) f) (succ I)
  have fix : lt (succ I) (succ d) :: Γ ⊢[PRAAx] monicMul p I zero zero (unit (monicPacket p I zero zero)) b ≐ b := by
    refine (monic_unit_action _ _ _ _ _ hp.wk lo.wk hr.wk).eqTrans ?_
    have atRow := project_jet_at p I (succ d) f (succ I) hi
    refine (scalar_right_congr _ _ _ atRow).eqTrans ((scale_mul _ _ _ _ _ pos.wk).eqTrans ?_)
    ipra_rw [one_mul] using [subst_scalarVector]
    exact atRow.eqSymm
  have coo := coordinate_map_leading projectBody q D R S p I zero zero (pairT p I) d E f
    (succ I) hom.wk hq.wk hD.wk hR.wk hp.wk lo.wk hr.wk hd.wk (Common.one_le_succ I) hi he.wk data.andE₁ fix
  exact (project_body _ _ _).eqSymm.eqTrans (coo.eqTrans ((project_body _ _ _).eqTrans data.andE₂))

#print axioms coordinate_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
