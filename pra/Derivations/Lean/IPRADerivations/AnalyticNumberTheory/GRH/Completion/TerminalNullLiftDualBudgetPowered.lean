import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetComparison

/-! Recover the per-word integrality test from cleared comparisons with powered expansions on the same transpose. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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
open ReplayLinear (edgePowers edge_powers_integral common_scale_order)
open RationalArithmetic (multiply_guard)
open Products (fact)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def poweredRows (Ω : Set (Fm PTm 1)) (P b S Y r J D I : PTm 1) (G : PTm 2) : Prop :=
  let U := volume a.Q b a.m
  let d := traceHeightSum Y r r
  let R := network a P (tariffsAt a b) b (unitInput a b)
  let B := dualMatrix a P R U b d
  ∀ i : PTm 1, lt i (slotTerms b S Y r) ∈ Ω →
    (coefficient (slotFilling b S Y r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i (slotCount a.Q b)) (slotCount a.Q b) ≐ d) ∈ Ω →
    ∀ l : PTm 1, lt l a.degree ∈ Ω →
      matchesPowers a Ω P b d U J D I (multiply (natCode (pw a.p (needed a b D I d i)))
        (pairing d U i G B J (var 0) l)) G

theorem graded_of_powers (g : Generated M x) (P b S Y r J D I C : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (hb : le b a.N ∈ theory M x) (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (h : poweredRows a (theory M x) P b S Y r J D I G) :
    gradedRows a (theory M x) P b S Y r J D I G := by
  intro i hi live deg l hl
  let d := traceHeightSum Y r r
  let U := volume a.Q b a.m
  have nil : Uses (theory M x) [] := by simp [Uses]
  refine matches_integral a g P b d U J D I C _ G hp hI hs hb perm lim ?_ (h i hi live deg l hl)
  exact close (maximal M x) nil (multiply_guard _ _)

#print axioms graded_of_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
