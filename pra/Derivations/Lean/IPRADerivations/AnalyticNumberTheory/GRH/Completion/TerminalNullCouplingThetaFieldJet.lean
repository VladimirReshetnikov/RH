import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldProjection

/-! The determinant comparison with a computed auxiliary field.

The hypothesis still asks for the source read, integrality, the
parameter data and a projected series for each form. No root of
unity, separation witnesses or scalar Gram equation are requested. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def fieldJet (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b D I d : PTm 1) (G : PTm 2) : Prop :=
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume a.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (f : PTm 2) (R S U V T Λ H K c B k y C : PTm 1),
    let Y := sourceJet a b d D R S C (fieldExponent f a b D d H c k y)
    fieldEquations f a b D I d R S U V T Λ H K c B k y ∈ Ω ∧
    ∀ j l : PTm 1, word j → lt l D ∈ Ω →
      (normalizedRead a.p D d L D R S X V Y j l ≐
        entry (target a.p d D R S (inst2 G j (var 0))) l) ∈ Ω)

theorem projected_jet_of_field (a : FamilyNetwork 1) (b D I d : PTm 1)
    (G : PTm 2) (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (jet : fieldJet a (theory M x) b D I d G) :
    projectedJet a (theory M x) b D I d G := by
  refine ⟨jet.1, fun hd => ?_⟩
  obtain ⟨f,R,S,U,V,T,Λ,H,K,c,B,k,y,C,data,read⟩ := jet.2 hd
  have ctx := prepend hp (prepend perm (prepend data (by simp [Uses] : Uses (theory M x) [])))
  refine ⟨R,S,U,V,C,Λ,fieldExponent f a b D d H c k y,?_,read⟩
  exact close (maximal M x) ctx (projection_of_field f a b D I d R S U V T Λ H K c B k y
    (item ctx 0) (item ctx 1) (item ctx 2))

theorem comparison_of_field_jet (a : FamilyNetwork 1) (gen : Generated M x)
    (b D I C d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (jet : fieldJet a (theory M x) b D I d G) :
    comparison a (theory M x) b D d G :=
  comparison_of_projected_jet a gen b D I C d G hp perm hs
    (projected_jet_of_field a b D I d G hp perm jet)

#print axioms projected_jet_of_field
#print axioms comparison_of_field_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
