import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComputedInputs

/-! # Compare the original source using the computed factor family

Supply the two curve constants and the high precision forms. The
theta factors and the integral prefactors are now fixed programs.
The corrected coefficients must pass the divisibility test. The
rescaled read and integrality of the original coefficients are still
required, as are the parameter packet and reduced curve inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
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

/-- The comparison data with a choice of local test on the form and correction programs. -/
def curveJetWith
    (check : (Ω : Set (Fm PTm 1)) → (l f : PTm 2) →
      (p k F R S X d L W a h z u : PTm 1) → Prop)
    (s : CurveBranch) (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (H c B b D I d : PTm 1) (G : PTm 2) : Prop :=
  let v := curveNetwork s a H d
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume v.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode (pw a.p (d+quo d D))) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (l f : PTm 2) (R S U V C T Z A k r h z u : PTm 1),
    let J := curveProgram l a.p (d+d) D R S X d L r h z
    let Y := commonSource J v H c b D d R S C k (var 0)
    neg (dvd a.p k) ∈ Ω ∧ parameterPacket q a.p D I R S U V ∈ Ω ∧
    curveRows s Ω f a H b D I d T Z A B k u ∧
    check Ω l f a.p (d+d) D R S X d L ((b*a.m)*H) r h z u ∧
    ∀ j : PTm 1, word j →
      (entry Y (FiniteSeries.wordIndex d L j d) ≐
        rescaledCoefficient a.p D d R S U (inst2 G j (var 0))) ∈ Ω)

def computedJet := curveJetWith computedInputs

theorem rescaled_of_computed_jet (s : CurveBranch) (a : FamilyNetwork 1)
    (H c B b D I d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (jet : computedJet s a (theory M x) H c B b D I d G) :
    rescaledJet s a (theory M x) H c B b D I d G := by
  refine ⟨jet.1,fun hd => ?_⟩
  obtain ⟨l,f,R,S,U,V,J,T,Z,A,k,r,h,z,u,hk,packet,rows,tests,read⟩ := jet.2 hd
  let L := volume (curveNetwork s a H d).Q b a.m
  let X := MonicBasis.basis (pw a.p (d+d)) D one
  let Y := curveProgram l a.p (d+d) D R S X d L r h z
  let W := prefactorProgram l f a.p (d+d) D R S X d L r h z u
  exact ⟨Y,f,W,R,S,U,V,J,T,Z,A,k,var 0,u,var 0,hk,packet,rows,
    factors_of_computed_inputs s a l f H b D I d R S U V T Z A B k r h z u hp packet rows tests,read⟩

theorem comparison_of_computed_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : computedJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_rescaled_jet s a gen H c B b D I C d G hp valid sq hB hs
    (rescaled_of_computed_jet s a H c B b D I d G hp jet)

#print axioms rescaled_of_computed_jet
#print axioms comparison_of_computed_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
