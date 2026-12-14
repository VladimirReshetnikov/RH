import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetGraded

/-! Use the fixed network tariff and the individual residual frame grades in the derivative estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

/-- Test the graded rows at any width covering the source and substitution bounds. -/
theorem graded_selector_at (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (columns : tableBounds V a.m a.Q b ∈ theory M x)
    (J : PTm 1) :
    let A := fullNetwork a V b
    let W := tariffsAt A b
    let E := fullLabels A.m A.Q
    let T := records A.records E V G Z A.m A.Q b
    let S := sites T A.records A.Q
    let Y := targets T A.records A.Q
    let r := width A.records A.Q
    let d := traceHeightSum Y r r
    let U := volume A.Q b A.m
    let R := A.changedRow (fillings T A.records A.Q) r d U L
    let F := jetFunctional d U L
    let H := rowOrder A.p (A.shift D I d w) (clearRow R A.words) i
    let P := H + VectorGrid.depth (succ H + guardDigits A.p F J) J zero
    le (gridWidth A b T d) J ∈ theory M x →
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    enough (histogram A V) A.counts A.Q A.N ∈ theory M x →
    le (MinorBudget.total MinorBudget.chargeBody A.records W V A.Q) w ∈ theory M x →
    nonzero (entry R i) ∈ theory M x →
    gradedRows A (theory M x) (succ P) b S Y r J D I L →
    clearedEstimate A.p A.J D I C d (slotCost A.p A.Q b d) w A.fees (entry R i) ∈ theory M x := by
  intro A W E T S Y r d U R F H P high hi fits num charge hq it
  obtain ⟨ok,lab,shape⟩ := full_network a V b G Z columns hb
  have ctx := prepend charge (by simp [Uses] : Uses (theory M x) [])
  have paid : le (MinorBudget.total MinorBudget.chargeBody A.records W V A.Q) (A.shift D I d w)
      ∈ theory M x := close (maximal M x) ctx (le_trans (item ctx 0) (le_add_left _ _))
  exact budget_estimate_at A g hp D I C hI hs perm lim b hb ok i hi fits E V G Z W w L lab shape J high paid hq
    (reserve_graded A (succ P) E V G Z b J D I w L hp hs.1 hb shape num charge it)

theorem graded_selector (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (columns : tableBounds V a.m a.Q b ∈ theory M x) :
    let A := fullNetwork a V b
    let W := tariffsAt A b
    let E := fullLabels A.m A.Q
    let T := records A.records E V G Z A.m A.Q b
    let S := sites T A.records A.Q
    let Y := targets T A.records A.Q
    let r := width A.records A.Q
    let d := traceHeightSum Y r r
    let U := volume A.Q b A.m
    let R := A.changedRow (fillings T A.records A.Q) r d U L
    let F := jetFunctional d U L
    let H := rowOrder A.p (A.shift D I d w) (clearRow R A.words) i
    let J := gridWidth A b T d
    let P := H + VectorGrid.depth (succ H + guardDigits A.p F J) J zero
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    enough (histogram A V) A.counts A.Q A.N ∈ theory M x →
    le (MinorBudget.total MinorBudget.chargeBody A.records W V A.Q) w ∈ theory M x →
    nonzero (entry R i) ∈ theory M x →
    gradedRows A (theory M x) (succ P) b S Y r J D I L →
    clearedEstimate A.p A.J D I C d (slotCost A.p A.Q b d) w A.fees (entry R i) ∈ theory M x := by
  intro A W E T S Y r d U R F H J P
  have nil : Uses (theory M x) [] := by simp [Uses]
  exact graded_selector_at a g hp D I C hI hs perm lim b hb i V G Z w L columns J
    (close (maximal M x) nil (le_refl J))

#print axioms graded_selector_at
#print axioms graded_selector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
