import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeRead

/-! # What must agree with the global source at three

The arithmetic data are fixed before selecting a word. For each
word compare a single normalized vector with the scalar target.
The degree-zero case still requires integrality. -/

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
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def threeSource (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b d : PTm 1) (G : PTm 2) : Prop :=
  let z := threeNetwork a
  let p : PTm 1 := num 3
  let q := pw p (d+d)
  let D := inertDegree p
  let u := pred q * primePowerInverse p (d+d) two
  let R := weightedRoot q p u
  let X := MonicBasis.basis q D one
  let N := volume z.Q b z.m
  let word := fun j => degreeWord d N j d ∈ Ω
  (∀ j : PTm 1, word j → integral p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ S s t W : PTm 1,
    let V := scalarVector q D (pred q) (actionScalar q D R S two)
    let A := sourceJet z b d D R S W (threeResult a b d S s t).2
    let H := degreeFactor q D R S X V D d
    ∀ j : PTm 1, word j →
      (monicMul q D R S H (entry A (FiniteSeries.wordIndex d N j d)) ≐
        target p d D R S (inst2 G j (var 0))) ∈ Ω)

theorem comparison_of_three_source (a : FamilyNetwork 1) (gen : Generated M x)
    (b d : PTm 1) (G : PTm 2)
    (cut : lt d (pw (num 3) a.r) ∈ theory M x)
    (src : threeSource a (theory M x) b d G) :
    comparison (threeNetwork a) (theory M x) b (inertDegree (num 3)) d G := by
  by_cases hd : le one d ∈ theory M x
  · obtain ⟨S,s,t,W,read⟩ := src.2 hd
    let z := threeNetwork a
    let p : PTm 1 := num 3
    let D := inertDegree p
    let data := threeResult a b d S s t
    obtain ⟨hp,perm,hs,proj⟩ := three_conditions a b d S s t hd cut
    refine comparison_of_projected_jet z gen b D D (p+one) d G hp perm hs ?_
    refine ⟨src.1,fun _ => ⟨_,S,_,_,W,data.1,data.2,proj,?_⟩⟩
    intro j l word _
    have ctx := prepend (read j word) (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) ctx (entry_congr (item ctx 0) (.eqRefl l))
  · exact ⟨src.1,fun h => (hd h).elim⟩

#print axioms comparison_of_three_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
