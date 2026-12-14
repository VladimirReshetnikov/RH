import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectList
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket

/-! Read a projected edge as one scalar action on a power of a routed sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

def routedSum (p d Q b m T e I : PTm n) :=
  degreeList d (volume Q b m) p I (gammaWords d Q b m T (pw p e))
    (unit (monicPacket p I zero zero)) (pw p e + one)
ipra_subst routedSum [subst_degreeList,subst_volume,subst_gammaWords,pw,subst_unit,subst_monicPacket]

def projectedAtom (p d Q b m T e j I V : PTm n) :=
  let N := wordLength d (volume Q b m)
  jetAct p I zero zero N (scalarVector p I one V)
    (jetPower p I zero zero N (routedSum p d Q b m T e I) (pw p j))
ipra_subst projectedAtom [subst_jetAct,subst_wordLength,subst_volume,subst_scalarVector,
  subst_jetPower,subst_routedSum,pw]

theorem project_atom (p d Q b m T B e j q D I R S U V Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    let L := volume Q b m
    Γ ⊢[PRAAx] projectJet p I (wordLength d L)
      (wordTable d L q D (couplingAtom p d Q b m T e j q D Z)) ≐
        projectedAtom p d Q b m T e j I Z := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨big,hq,hd,hi,hD,_,hR,low,_,_⟩
  have pos := le_trans Common.one_le_two big
  have hq' := le_trans Common.one_le_two hq
  have hom := projection_hom p q D I R S zero big hq hd hi hD hR low
  refine (jet_map_congr projectBody _ _ (degree_list_atom _ _ _ _ _ _ _ _ _ _ _ _ hp perm hq')).eqTrans ?_
  refine (project_degree_list p q D I R S _ _ _ _ _ pos hq' hd hD hom).eqTrans ?_
  refine (degree_list_atom p d Q b m T B e j p I _ hp perm pos).eqSymm.eqTrans ?_
  exact coupling_atom_power p d Q b m T B e j p I zero zero _ hp perm big hi (pw_one_le pos I)

#print axioms project_atom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
