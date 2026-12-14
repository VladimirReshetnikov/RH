import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedRead

/-! Use the homogeneously cleared product in the original comparison.

The curve calculation and the coefficient read use the same table of
source exponents. The change of clearing is internal to the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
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

def clearedJet (s : CurveBranch) (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (H c B b D I d : PTm 1) (G : PTm 2) : Prop :=
  let z := curveNetwork s a H d
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume z.Q b z.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (f : PTm 2) (R S U V T Z A k y C : PTm 1),
    let Y := clearedSource z b d D R S C (fieldExponent f z b D d H c k y)
    neg (dvd a.p k) ∈ Ω ∧ parameterPacket q a.p D I R S U V ∈ Ω ∧
    curveRows s Ω f a H b D I d T Z A B k y ∧
    ∀ j l : PTm 1, word j → lt l D ∈ Ω →
      (normalizedRead a.p D d L D R S X V Y j l ≐
        entry (target a.p d D R S (inst2 G j (var 0))) l) ∈ Ω)


theorem curve_of_cleared_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (valid : s.guard a.p ∈ theory M x) (sq : (H*c ≐ B*B) ∈ theory M x)
    (hB : neg (dvd a.p B) ∈ theory M x)
    (jet : clearedJet s a (theory M x) H c B b D I d G) :
    curveJet s a (theory M x) H c B b D I d G := by
  refine ⟨jet.1, fun hd => ?_⟩
  obtain ⟨f,R,S,U,V,T,Z,A,k,y,C,hk,packet,rows,read⟩ := jet.2 hd
  refine ⟨f,R,S,U,V,T,Z,A,k,y,C,hk,packet,rows,?_⟩
  have ctx := prepend hp (prepend sq (prepend hB (prepend hk (prepend packet
    (by simp [Uses] : Uses (theory M x) [])))))
  have hi := close (maximal M x) ctx (item ctx 4).andE₂.andE₂.andE₂.andE₁
  have inputs := cyclotomic_inputs_of_curve s gen f a H b D I d T Z A c B k y hp valid hd hi sq hB rows
  have data := prepend inputs ctx
  let Λ := curveWeights s a.p H I d T Z A
  let z := curveNetwork s a H d
  have proj := close (maximal M x) data (projection_of_cyclotomic f (curveEdges s a d)
    H b D I d R S U V T Λ c B k y (item data 1) (item data 2) (item data 3)
    (item data 4) (item data 5) (item data 0))
  intro j l w hl
  have pair := prepend proj (prepend w (prepend (read j l w hl) ctx))
  have eq := cleared_source_read z b D I d R S U V Λ C (fieldExponent f z b D d H c k y)
    j l (item pair 3) (item pair 0) (item pair 1)
  exact close (maximal M x) pair (eq.eqTrans (item pair 2))

theorem comparison_of_cleared_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : clearedJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_curve_jet s a gen H c B b D I C d G hp valid sq hB hs
    (curve_of_cleared_jet s a gen H c B b D I d G hp valid sq hB jet)

#print axioms curve_of_cleared_jet
#print axioms comparison_of_cleared_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
