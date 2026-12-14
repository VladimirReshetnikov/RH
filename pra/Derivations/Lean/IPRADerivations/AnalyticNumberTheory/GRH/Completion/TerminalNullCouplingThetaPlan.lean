import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaValue

/-! Assemble the ordered expansion into a single source plan, with no supplied list or admissibility certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

/-- The complete ordered expansion at degree d. The fields W and Λ contain
coefficients in the algebra, with V the inverse unit from the root relation. -/
def plan (b d F R S V W Λ : PTm 1) : SourcePlan :=
  let U := volume a.Q b a.m
  let v := ReplayLinear.extend a
  let N := volume v.Q (Syn.shift b) v.m
  let D := Syn.shift d
  let i := selected v.p v.r D N v.edges (var 0)
  ⟨size a.p a.r d U a.edges, edgeList v.r D N i, powerList v.r D N i,
    blocks v.r D N i, letter D N i, prefDegree D N (letter D N i),
    value v.p v.r D N (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift V) (Syn.shift W) (Syn.shift Λ) i⟩

theorem plan_fits (b d F R S V W Λ : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p) :
    Γ ⊢[PRAAx] (plan a b d F R S V W Λ).natural.fits a b d := by
  ipra_enter [ht] with [hp] using [subst_prime]
  change _ ⊢[PRAAx] lt _ (Syn.shift (size a.p a.r d (volume a.Q b a.m) a.edges)) at ht
  simp only [Syn.shift,subst_size,subst_volume] at ht
  have h := fields _ _ _ _ _ _ ht
  exact .andI h.andE₁ (.andI (VectorJet.nat_integral _ _ hp) h.andE₂)

#print axioms plan_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
