import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMatrixInputs

/-! # The comparison from a matrix, two curve constants and one coefficient list

Support, low order, both derivative equations and both programs
are derived. The scalar slope rows are independent of the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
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

def matrixJet (s : CurveBranch) (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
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
    reducedRows s Ω f a H b D I d R S T Z A B k P u ∧
    matrixTwists s Ω a.p (d+d) D R S X d L ((b*a.m)*H) r h P ∧
    ∀ j : PTm 1, word j →
      (entry Y (FiniteSeries.wordIndex d L j d) ≐
        rescaledCoefficient a.p D d R S U (inst2 G j (var 0))) ∈ Ω)

theorem slope_of_matrix_jet (s : CurveBranch) (a : FamilyNetwork 1)
    (H c B b D I d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (jet : matrixJet s a (theory M x) H c B b D I d G) :
    slopeJet s a (theory M x) H c B b D I d G := by
  refine ⟨jet.1,fun hd => ?_⟩
  obtain ⟨f,R,S,U,V,J,T,Z,A,k,r,h,P,u,hk,packet,low,eq,rows,rel,read⟩ := jet.2 hd
  let q := pw a.p (d+d)
  let L := volume (curveNetwork s a H d).Q b a.m
  let X := MonicBasis.basis q D one
  exact ⟨matrixProgram q D R S d L P,correctionProgram f q D R S d L P u,
    R,S,U,V,J,T,Z,A,k,r,h,var 0,var 0,hk,packet,
    curve_rows_of_reduced s f a H b D I d R S T Z A B k P u low rows,
    slope_inputs_of_matrix s f a.p D I R S X d L _ r h P u U V hp hd packet eq rel,read⟩

theorem comparison_of_matrix_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : matrixJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_slope_jet s a gen H c B b D I C d G hp valid sq hB hs
    (slope_of_matrix_jet s a H c B b D I d G hp jet)

#print axioms slope_of_matrix_jet
#print axioms comparison_of_matrix_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
