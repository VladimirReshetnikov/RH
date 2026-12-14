import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclotomicProjection

/-! Local comparison for the network of cyclotomic partners.

The period H, repeat count c and square bound B are fixed before
choosing the series data. Neither the field presentation nor the
site permutations are part of the existential input. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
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

def cyclotomicJet (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (H c B b D I d : PTm 1) (G : PTm 2) : Prop :=
  let z := cyclotomicNetwork a H
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume z.Q b z.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (f : PTm 2) (R S U V T Λ k y C : PTm 1),
    let Y := sourceJet z b d D R S C (fieldExponent f z b D d H c k y)
    neg (dvd a.p k) ∈ Ω ∧ parameterPacket q a.p D I R S U V ∈ Ω ∧
    cyclotomicInputs f a H b D I d T Λ B k y ∈ Ω ∧
    ∀ j l : PTm 1, word j → lt l D ∈ Ω →
      (normalizedRead a.p D d L D R S X V Y j l ≐
        entry (target a.p d D R S (inst2 G j (var 0))) l) ∈ Ω)

theorem projected_jet_of_cyclotomic (a : FamilyNetwork 1) (H c B b D I d : PTm 1)
    (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (jet : cyclotomicJet a (theory M x) H c B b D I d G) :
    projectedJet (cyclotomicNetwork a H) (theory M x) b D I d G := by
  refine ⟨jet.1, fun hd => ?_⟩
  obtain ⟨f,R,S,U,V,T,Λ,k,y,C,hk,packet,inputs,read⟩ := jet.2 hd
  have ctx := prepend hp (prepend sq (prepend hB (prepend hk (prepend packet (prepend inputs
    (by simp [Uses] : Uses (theory M x) []))))))
  refine ⟨R,S,U,V,C,Λ,fieldExponent f (cyclotomicNetwork a H) b D d H c k y,?_,read⟩
  exact close (maximal M x) ctx (projection_of_cyclotomic f a H b D I d R S U V T Λ c B k y
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5))

theorem comparison_of_cyclotomic_jet (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : cyclotomicJet a (theory M x) H c B b D I d G) :
    comparison (cyclotomicNetwork a H) (theory M x) b D d G := by
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes a H c B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_projected_jet (cyclotomicNetwork a H) gen b D I C d G hp perm hs
    (projected_jet_of_cyclotomic a H c B b D I d G hp sq hB jet)

#print axioms projected_jet_of_cyclotomic
#print axioms comparison_of_cyclotomic_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
