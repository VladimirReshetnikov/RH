import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket

/-! # Comparing one weighted source with the global target

After the local network calculation the remaining comparison uses
one prefactor for all addresses. The integral clause includes degree
zero. The network certificate is only needed at positive degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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
open HeckeColengthResidueSums (scalarVector)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {M : PRAModel} {x : M.V}

def weightedSource (z : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b d m : PTm 1)
    (exponent : PTm 1 → PTm 1) (G : PTm 2) : Prop :=
  let p := z.p
  let q := pw p (d+d)
  let D := inertDegree p
  let u := pred q * primePowerInverse p (d+d) m
  let R := weightedRoot q p u
  let X := MonicBasis.basis q D one
  let N := volume z.Q b z.m
  let word := fun j => degreeWord d N j d ∈ Ω
  (∀ j : PTm 1, word j → integral p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ S W : PTm 1,
    let V := scalarVector q D (pred q) (actionScalar q D R S m)
    let A := sourceJet z b d D R S W (exponent S)
    let H := degreeFactor q D R S X V D d
    ∀ j : PTm 1, word j →
      (monicMul q D R S H (entry A (FiniteSeries.wordIndex d N j d)) ≐
        target p d D R S (inst2 G j (var 0))) ∈ Ω)

theorem comparison_of_weighted_source (z : FamilyNetwork 1) (gen : Generated M x)
    (b d m : PTm 1) (exponent : PTm 1 → PTm 1) (G : PTm 2)
    (src : weightedSource z (theory M x) b d m exponent G)
    (cert : le one d ∈ theory M x → ∀ S : PTm 1,
      let p := z.p
      let q := pw p (d+d)
      let D := inertDegree p
      let u := pred q * primePowerInverse p (d+d) m
      let R := weightedRoot q p u
      let L := actionScalar q D R S
      let V := scalarVector q D (pred q) (L m)
      prime p ∈ theory M x ∧ z.permutation ∈ theory M x ∧ scales p D D (p+one) ∈ theory M x ∧
        ∃ Λ : PTm 1, networkProjection z b D D d R S (L u) V Λ (exponent S) ∈ theory M x) :
    comparison z (theory M x) b (inertDegree z.p) d G := by
  by_cases hd : le one d ∈ theory M x
  · obtain ⟨S,W,read⟩ := src.2 hd
    obtain ⟨hp,perm,hs,Λ,proj⟩ := cert hd S
    let D := inertDegree z.p
    refine comparison_of_projected_jet z gen b D D (z.p+one) d G hp perm hs ?_
    refine ⟨src.1,fun _ => ⟨_,S,_,_,W,Λ,exponent S,proj,?_⟩⟩
    intro j l word _
    have ctx := prepend (read j word) (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx (entry_congr (item ctx 0) (.eqRefl l))
  · exact ⟨src.1,fun h => (hd h).elim⟩

#print axioms comparison_of_weighted_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
