import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveNetwork

/-! Local comparison from individual projected curve equations.

The network uses the actual digit cutoff and the cyclotomic sites.
The coefficient multiplying the exponent and the argument scale
are common to all forms. Agreement of the original integral source
with the reduced equations and the normalized read remain inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

def curveJet (s : CurveBranch) (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (H c B b D I d : PTm 1) (G : PTm 2) : Prop :=
  let z := curveNetwork s a H d
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume z.Q b z.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (f : PTm 2) (R S U V T Z A k y C : PTm 1),
    let Y := sourceJet z b d D R S C (fieldExponent f z b D d H c k y)
    neg (dvd a.p k) ∈ Ω ∧ parameterPacket q a.p D I R S U V ∈ Ω ∧
    curveRows s Ω f a H b D I d T Z A B k y ∧
    ∀ j l : PTm 1, word j → lt l D ∈ Ω →
      (normalizedRead a.p D d L D R S X V Y j l ≐
        entry (target a.p d D R S (inst2 G j (var 0))) l) ∈ Ω)

theorem cyclotomic_jet_of_curve (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (jet : curveJet s a (theory M x) H c B b D I d G) :
    cyclotomicJet (curveEdges s a d) (theory M x) H c B b D I d G := by
  refine ⟨jet.1, fun hd => ?_⟩
  obtain ⟨f,R,S,U,V,T,Z,A,k,y,C,hk,packet,rows,read⟩ := jet.2 hd
  have ctx := prepend packet (by simp [Uses] : Uses (theory M x) [])
  have hi := close (maximal M x) ctx (item ctx 0).andE₂.andE₂.andE₂.andE₁
  refine ⟨f,R,S,U,V,T,curveWeights s a.p H I d T Z A,k,y,C,hk,packet,?_,read⟩
  exact cyclotomic_inputs_of_curve s gen f a H b D I d T Z A c B k y hp valid hd hi sq hB rows

theorem comparison_of_curve_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : curveJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_cyclotomic_jet (curveEdges s a d) gen H c B b D I C d G hp sq hB hs
    (cyclotomic_jet_of_curve s a gen H c B b D I d G hp valid sq hB jet)

#print axioms cyclotomic_jet_of_curve
#print axioms comparison_of_curve_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
