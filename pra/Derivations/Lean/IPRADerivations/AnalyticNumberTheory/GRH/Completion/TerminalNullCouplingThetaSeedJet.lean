import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComputedJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeedInputs

/-! # Compare theta factors with twists computed from the two residue seeds

The branch selects the lift and the coefficient algebra. The
remaining identities concern the original curve and its norm,
with the arithmetic read and denominator bound unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2740000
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

def seedJet (s : CurveBranch) := curveJetWith (seedInputs s) s

theorem computed_of_seed_jet (s : CurveBranch) (a : FamilyNetwork 1)
    (H c B b D I d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (jet : seedJet s a (theory M x) H c B b D I d G) :
    computedJet s a (theory M x) H c B b D I d G := by
  refine ⟨jet.1,fun hd => ?_⟩
  obtain ⟨l,f,R,S,U,V,J,T,Z,A,k,r,h,z,u,hk,packet,rows,tests,read⟩ := jet.2 hd
  exact ⟨l,f,R,S,U,V,J,T,Z,A,k,r,h,z,u,hk,packet,rows,
    computed_of_seed_inputs s a l f H b D I d R S U V T Z A B k r h z u hp hd packet rows tests,read⟩

theorem comparison_of_seed_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : seedJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_computed_jet s a gen H c B b D I C d G hp valid sq hB hs
    (computed_of_seed_jet s a H c B b D I d G hp jet)

#print axioms computed_of_seed_jet
#print axioms comparison_of_seed_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
