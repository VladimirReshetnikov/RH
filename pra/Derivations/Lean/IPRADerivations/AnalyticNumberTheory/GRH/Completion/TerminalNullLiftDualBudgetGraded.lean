import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetSelectors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripCoupling

/-! Raise the individual scale of each live word to the common remaining shift in the derivative test. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianRationalHorner (qmul)
open SourceEvaluation (determinantSum fillings extent)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (coefficient)
open GaussianRationalHorner (qzero)
open ReplayLinear (network gridWidth localAgreement dualTest)
open RationalDeterminantPrimeIntegral (integral)
open LiftDual (dualMatrix flipMatrix subst_flipMatrix adjoint_flip pairing)
open ReplayLinear (commonOrder axis duality dualColumn multiplicity substitution)
open MinorSubst (degreeWord subst_degreeWord)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open VectorJet (rowVector)
open ReplayLinear (needed grade_allowance tariffsAt)
open SiteRead (unitInput tableBounds fullNetwork full_network fullLabels)
open GradeBudget (enough histogram filling)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- Test each live slot word at its own degree and frame charge. -/
def gradedRows (Ω : Set (Fm PTm 1)) (P b S Y r J D I : PTm 1) (G : PTm 2) : Prop :=
  let U := volume a.Q b a.m
  let d := traceHeightSum Y r r
  let R := network a P (tariffsAt a b) b (unitInput a b)
  let B := dualMatrix a P R U b d
  ∀ i : PTm 1, lt i (slotTerms b S Y r) ∈ Ω →
    (coefficient (slotFilling b S Y r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i (slotCount a.Q b)) (slotCount a.Q b) ≐ d) ∈ Ω →
    ∀ l : PTm 1, lt l a.degree ∈ Ω →
      integral a.p (multiply (natCode (pw a.p (needed a b D I d i)))
        (pairing d U i G B J (var 0) l)) ∈ Ω

theorem reserve_graded (P E V G Z b J D I w : PTm 1) (L : PTm 2)
    (hp : prime a.p ∈ theory M x) (hd : le one D ∈ theory M x)
    (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G Z a.m a.Q b) a.records a.Q ∈ theory M x)
    (num : enough (histogram a V) a.counts a.Q a.N ∈ theory M x)
    (hf : le (GradeBudget.filling a (tariffsAt a b) V) w ∈ theory M x) :
    let W := tariffsAt a b
    let T := records a.records E V G Z a.m a.Q b
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let r := width a.records a.Q
    let d := traceHeightSum Y r r
    let R := network a P W b (unitInput a b)
    let f := GradeBudget.filling a W V
    gradedRows a (theory M x) P b S Y r J D I L →
    scaledRows a (theory M x) P R (volume a.Q b a.m) b S Y r J (pw a.p (monus (a.shift D I d w) f)) L := by
  intro W T S Y r d R f it i hi live degree l hl
  have nz : neg (coefficient (slotFilling b S Y r) r d i ≐ qzero) ∈ theory M x := live
  have u := prepend hp (prepend hd (prepend hb (prepend shape (prepend num (prepend hf (prepend nz
    (prepend (it i hi live degree l hl) (by simp [Uses] : Uses (theory M x) []))))))))
  have bound := grade_allowance a E V G Z a.m b D I i w (item u 0) (item u 1) (item u 2) (item u 3)
    (item u 4) (item u 5) (item u 6)
  exact close (maximal M x) u
    (RationalPrimeDivisibility.integral_raise a.p (needed a b D I d i) (monus (a.shift D I d w) f) _ (item u 0) bound (item u 7))

#print axioms reserve_graded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
