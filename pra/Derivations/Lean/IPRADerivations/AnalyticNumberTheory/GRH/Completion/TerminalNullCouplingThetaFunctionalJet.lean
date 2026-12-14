import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDivisibilityJet

/-! # From the local functional equations to comparison

This criterion uses two identities in the original finite algebra and
a comparison of reduced products. It still requires the curve data,
the series test and the identification of the original coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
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
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def functionalJet (s : CurveBranch) (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (H c B b D I d : PTm 1) (G : PTm 2) : Prop :=
  let v := curveNetwork s a H d
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume v.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode (pw a.p (d+quo d D))) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (R S U V C T Z A k r h P π L₀ E W F : PTm 1),
    let l := matrixProgram q D R S d L P
    let J := curveProgram l a.p (d+d) D R S X d L r h (var 0)
    let Y := commonSource J v H c b D d R S C k (var 0)
    neg (dvd a.p k) ∈ Ω ∧ parameterPacket q a.p D I R S U V ∈ Ω ∧
    functionalData s a.p d D I R S π r h L₀ E W F ∈ Ω ∧
    reducedMatrix s Ω a H b D I d R S T Z A B k P L₀ ∧
    seriesTest s Ω a.p (d+d) D R S d (curveSeries a.p (d+d) D R S X d r h) ∧
    ∀ j : PTm 1, word j →
      (entry Y (FiniteSeries.wordIndex d L j d) ≐
        rescaledCoefficient a.p D d R S U (inst2 G j (var 0))) ∈ Ω)

theorem divisibility_of_functional_jet (s : CurveBranch) (a : FamilyNetwork 1)
    (H c B b D I d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (wide : le (a.p+one) D ∈ theory M x)
    (jet : functionalJet s a (theory M x) H c B b D I d G) :
    divisibilityJet s a (theory M x) H c B b D I d G := by
  refine ⟨jet.1,fun hd => ?_⟩
  obtain ⟨R,S,U,V,J,T,Z,A,k,r,h,P,π,L,E,W,F,hk,packet,data,rows,test,read⟩ := jet.2 hd
  obtain ⟨div,matched⟩ := functional_matrix s a H b D I d R S U V T Z A B k P r h π L E W F
    hp wide valid packet data rows
  exact ⟨R,S,U,V,J,T,Z,A,k,r,h,P,hk,packet,div,matched,test,read⟩

theorem comparison_of_functional_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (wide : le (a.p+one) D ∈ theory M x)
    (jet : functionalJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_divisibility_jet s a gen H c B b D I C d G hp valid sq hB hs wide
    (divisibility_of_functional_jet s a H c B b D I d G hp valid wide jet)

#print axioms divisibility_of_functional_jet
#print axioms comparison_of_functional_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
