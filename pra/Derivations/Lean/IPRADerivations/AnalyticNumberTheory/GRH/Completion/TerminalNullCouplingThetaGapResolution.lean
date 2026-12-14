import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectNetwork
import IPRADerivations.Algebra.FiniteSeries.GapExchange

/-! Use a scalar resolution to identify one weighted power in the projected coupling.

The argument works over an arbitrary monic relation of the same width.
Both products act on the same list of occurrences with the same weight. -/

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

theorem routed_power_independent (p I R S d Q b m T B e j C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (perm : Γ ⊢[PRAAx] siteMap T B Q) :
    let N := wordLength d (volume Q b m)
    let H := routedSum p d Q b m T e I
    Γ ⊢[PRAAx] jetAct p I R S N C (jetPower p I R S N H (pw p j)) ≐
      jetAct p I zero zero N C (jetPower p I zero zero N H (pw p j)) := by
  have hz := pw_one_le (le_trans Common.one_le_two hp.andE₁) I
  have same := (MonicBasis.unit_basis p I zero zero hp.andE₁ hI hz).eqTrans
    (MonicBasis.unit_basis p I R S hp.andE₁ hI hR).eqSymm
  refine Prf.eqTrans ?_ (coupling_atom_power p d Q b m T B e j p I zero zero C hp perm hp.andE₁ hI hz)
  apply Prf.eqSymm
  dsimp only [routedSum]
  ipra_rw [same] using [subst_jetAct,subst_jetPower,subst_degreeList]
  exact coupling_atom_power p d Q b m T B e j p I R S C hp perm hp.andE₁ hI hR

theorem gap_resolution (p I R S d Q b m T B e M W H j V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (route : Γ ⊢[PRAAx] gramRoute p I R S Q b m T e M W H) :
    let L := volume Q b m
    Γ ⊢[PRAAx] pairedGap p I R S (wordLength d L) L M (variableTable p I d L) W H e j
      (scalarVector p I one V) ≐ projectedAtom p d Q b m T e j I V := by
  have eq := pair_resolution p I R S d Q b m T B e M W H hp hI hR perm route
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_power_congr _ _ _ _ _ eq (.eqRefl _))).eqTrans ?_
  exact routed_power_independent _ _ _ _ _ _ _ _ _ _ _ _ _ hp hI hR perm

#print axioms routed_power_independent
#print axioms gap_resolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
