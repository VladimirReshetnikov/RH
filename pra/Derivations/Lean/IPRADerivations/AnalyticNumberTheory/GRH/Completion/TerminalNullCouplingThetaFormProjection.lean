import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFormInputs

/-! Deduce the network congruence from the individual form equations.

R and S specify the lift at precision p^(2d). P and T describe
the monic arithmetic used in the projected linear-form calculation.
Agreement with each projected input is required in that representation. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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

def formEquations (f : PTm 2) (a : FamilyNetwork n) (b D I d R S U V P T Λ M W H x : PTm n) :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  parameterPacket q a.p D I R S U V ⋏ lt P (pw a.p I) ⋏
    gramRoutes a.p I P T a.Q b a.m a.edges a.forward a.r M W H ⋏
    formInputs f q D a.p I P T d L a.edges Λ a.r M H x

def sourceExponent (f : PTm 2) (a : FamilyNetwork n) (b D d W H x : PTm n) :=
  weightedSum f (pw a.p (d+d)) D (wordLength d (volume a.Q b a.m)) H W x

theorem projection_of_forms (f : PTm 2) (a : FamilyNetwork n) (b D I d R S U V P T Λ M W H x : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (data : Γ ⊢[PRAAx] formEquations f a b D I d R S U V P T Λ M W H x) :
    Γ ⊢[PRAAx] networkProjection a b D I d R S U V Λ (sourceExponent f a b D d W H x) := by
  unfold formEquations at data
  dsimp only at data
  ipra_rcases data as ⟨packet,hP,res,inputs⟩
  have hI := packet.andE₂.andE₂.andE₂.andE₁
  have sum := project_form_sum f (pw a.p (d+d)) D a.p I R S U V P T d (volume a.Q b a.m)
    a.edges Λ a.r M W H x packet inputs
  dsimp only at sum
  ipra_rcases sum as ⟨supp,low,norm,eq⟩
  have main := network_resolution a.p I P T d a.Q b a.m a.edges a.forward a.inverse Λ a.r M W H
    hp hI hP perm res
  exact projection_of_routed_sum a b D I d R S U V Λ _ hp perm packet supp low norm (eq.eqTrans main)

#print axioms projection_of_forms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
