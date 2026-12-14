import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow
import IPRADerivations.Algebra.FiniteSeries.WeightedMap

/-! Reduce a sum of input series with its original integer multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_scales (q p D I R S U V : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    Γ ⊢[PRAAx] scaleFamily projectBody q D p I (pairT p I) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,hd,_,hi,_,_,_,_,_⟩
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  unfold scaleFamily
  ipra_enter with [pos,big,hd,hi] using [subst_homScale,dvd]
  refine (project_body _ _ _).eqTrans ?_
  exact (project_scale _ _ _ _ _ _ pos big hd hi).eqTrans
    (FiniteSeries.scalar_right_congr _ _ _ (project_body _ _ _).eqSymm)

theorem project_weighted (f g : PTm 2) (q p D I R S U V N H W x y : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      projectJet (Syn.shift p) (Syn.shift I) (Syn.shift N) (inst2 f (var 0) (Syn.shift x)) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] projectJet p I N (weightedSum f q D N H W x) ≐ weightedSum g p I N H W y := by
  have hom := packet_hom p q D I R S U V packet
  have scales := packet_scales q p D I R S U V packet
  refine jet_map_weighted projectBody f g q D R S p I zero zero (pairT p I) N H W x y hom scales ?_
  ipra_enter [hh]
  exact rows.allOpen.wk.impE hh

#print axioms packet_scales
#print axioms project_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
