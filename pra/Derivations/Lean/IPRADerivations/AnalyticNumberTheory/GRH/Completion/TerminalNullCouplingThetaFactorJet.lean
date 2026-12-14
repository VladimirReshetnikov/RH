import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCommonSource

/-! Use the product of the individual high-precision factors in the comparison.

Besides the curve rows, supply the factor equation at each index and
the normalized read of the actual product with the common power. The
integral prefactor of the combined exponential is computed internally. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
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

def factorJet (s : CurveBranch) (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (H c B b D I d : PTm 1) (G : PTm 2) : Prop :=
  let v := curveNetwork s a H d
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume v.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (h f g : PTm 2) (R S U V C T Z A k z u y : PTm 1),
    let Y := commonSource h v H c b D d R S C k z
    neg (dvd a.p k) ∈ Ω ∧ parameterPacket q a.p D I R S U V ∈ Ω ∧
    curveRows s Ω f a H b D I d T Z A B k u ∧
    factorInputs Ω h f g a.p (d+d) D R S X d L ((b*a.m)*H) z u y ∧
    ∀ j l : PTm 1, word j → lt l D ∈ Ω →
      (normalizedRead a.p D d L D R S X V Y j l ≐
        entry (target a.p d D R S (inst2 G j (var 0))) l) ∈ Ω)

theorem cleared_of_factor_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (jet : factorJet s a (theory M x) H c B b D I d G) :
    clearedJet s a (theory M x) H c B b D I d G := by
  refine ⟨jet.1, fun hd => ?_⟩
  obtain ⟨h,f,g,R,S,U,V,C,T,Z,A,k,z,u,y,hk,packet,rows,factors,read⟩ := jet.2 hd
  let v := curveNetwork s a H d
  refine ⟨f,R,S,U,V,T,Z,A,k,u,factorWords g v H c b D d R S C k y,hk,packet,rows,?_⟩
  have eq := factor_source_of_rows s a gen h f g H c B b D I d R S U V C T Z A k z u y hp packet rows factors
  intro j l w hl
  have ctx := prepend packet (prepend eq (prepend (read j l w hl)
    (by simp [Uses] : Uses (theory M x) [])))
  have common := factor_source_common h v H c b D I d R S U V C k z (item ctx 0)
  have change := (item ctx 1).eqSymm.eqTrans common
  exact close (maximal M x) ctx ((normalized_read_congr _ _ _ _ _ _ _ _ _ _ _ _ _ change).eqTrans
    (item ctx 2))

theorem comparison_of_factor_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : factorJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_cleared_jet s a gen H c B b D I C d G hp valid sq hB hs
    (cleared_of_factor_jet s a gen H c B b D I d G hp jet)

#print axioms cleared_of_factor_jet
#print axioms comparison_of_factor_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
