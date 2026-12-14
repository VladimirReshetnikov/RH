import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMatchedRows

/-! # The comparison with all reduced tables computed

One common polynomial per branch replaces the two unknown tables
per form. Keep the products in the source and auxiliary algebras
separate until the final comparison of retained coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def matchedJet (s : CurveBranch) (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (H c B b D I d : PTm 1) (G : PTm 2) : Prop :=
  let v := curveNetwork s a H d
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume v.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode (pw a.p (d+quo d D))) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (f : PTm 2) (R S U V C T Z A k r h P u : PTm 1),
    let l := matrixProgram q D R S d L P
    let J := curveProgram l a.p (d+d) D R S X d L r h (var 0)
    let Y := commonSource J v H c b D d R S C k (var 0)
    neg (dvd a.p k) ∈ Ω ∧ parameterPacket q a.p D I R S U V ∈ Ω ∧
    correctionOrder f q D u ∈ Ω ∧ slopeRows f a.p (d+d) D R S X d r h (s.period a.p) u ∈ Ω ∧
    matchedRows s Ω f a H b D I d R S T Z A B k P u ∧
    seriesTest s Ω a.p (d+d) D R S d (curveSeries a.p (d+d) D R S X d r h) ∧
    ∀ j : PTm 1, word j →
      (entry Y (FiniteSeries.wordIndex d L j d) ≐
        rescaledCoefficient a.p D d R S U (inst2 G j (var 0))) ∈ Ω)

theorem univariate_jet_iff_matched (s : CurveBranch) (a : FamilyNetwork 1)
    (H c B b D I d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x) :
    univariateJet s a (theory M x) H c B b D I d G ↔ matchedJet s a (theory M x) H c B b D I d G := by
  constructor
  · intro jet
    refine ⟨jet.1,fun hd => ?_⟩
    obtain ⟨f,R,S,U,V,J,T,Z,A,k,r,h,P,u,hk,packet,low,eq,rows,test,read⟩ := jet.2 hd
    have iffRows := reduced_rows_iff_matched s f a H c b D I d R S T Z A B k P u U V hp valid hd sq hB packet
    exact ⟨f,R,S,U,V,J,T,Z,A,k,r,h,P,u,hk,packet,low,eq,iffRows.mp rows,test,read⟩
  · intro jet
    refine ⟨jet.1,fun hd => ?_⟩
    obtain ⟨f,R,S,U,V,J,T,Z,A,k,r,h,P,u,hk,packet,low,eq,rows,test,read⟩ := jet.2 hd
    have iffRows := reduced_rows_iff_matched s f a H c b D I d R S T Z A B k P u U V hp valid hd sq hB packet
    exact ⟨f,R,S,U,V,J,T,Z,A,k,r,h,P,u,hk,packet,low,eq,iffRows.mpr rows,test,read⟩

theorem comparison_of_matched_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : matchedJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_univariate_jet s a gen H c B b D I C d G hp valid sq hB hs
    ((univariate_jet_iff_matched s a H c B b D I d G hp valid sq hB).mpr jet)

#print axioms univariate_jet_iff_matched
#print axioms comparison_of_matched_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
