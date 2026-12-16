import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareGridFloor
import IPRADerivations.Algebra.FiniteSeries.RationalWordSliceTrace

/-! # The quartic estimate from nonzero slices

Only a positive degree with a nonzero coefficient requires a rational
grid calculation. One exponent works on the entire slice. The same
source can be supplied by scalar, vector or matrix trace averages. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (wordSliceSource integral_constant_slice word_slice_of_live)
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (septicGrid)
open ModularArithmetic (frameInverse)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open MinorSource (records targets width)
open MinorSubst (volume degreeWord)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceEvaluation (fillings)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalJetExponential (inertDegree)
open RationalPrimeValuation (nonzero)
open RationalPrimeSumFloor (atLeast)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (QuarticPrime)
open TerminalNullFrame.LiftDual
open ReplayLinear (tariffsAt)
open SiteRead (tableBounds fullNetwork fullLabels)
open GradeBudget (enough histogram)

variable {M : PRAModel} {x : M.V}

def squareSliceSource (a : FamilyNetwork 1) (p : PTm 1) (Ω : Set (Fm PTm 1)) (b d : PTm 1)
    (G : PTm 2) : Prop :=
  let z := squareNetwork a p
  let L := volume z.Q b z.m
  let D := inertDegree p
  let B := septicGrid p d L z.Q (ReducedResidues.labels D) (frameInverse p D one) (b*z.m)
  wordSliceSource Ω p d L B D (num 4) (num 28) (fun e => inst2 G e (var 0))

theorem septic_square_slice_conditions {p : PTm 1}
    (prime : Primes.prime p ∈ theory M x)
    (a : FamilyNetwork 1) (b d : PTm 1) (G : PTm 2)
    (source : squareSliceSource a p (theory M x) b d G) :
    let z := squareNetwork a p
    let L := volume z.Q b z.m
    (le one d ∈ theory M x → squareGridMatch a p (theory M x) b d G) ∧
    (le one d ∉ theory M x → ∀ e, degreeWord d L e d ∈ theory M x →
      integral p (RationalArithmetic.multiply (natCode (pw p (d+d))) (inst2 G e (var 0))) ∈ theory M x) := by
  intro z L
  let D := inertDegree p
  refine ⟨?_,integral_constant_slice (maximal M x) G p _ d L (var 0) prime source.1⟩
  intro hd
  obtain ⟨A,j,ha,read⟩ := word_slice_of_live (maximal M x) p d L _ D (D*(one*one))
    (num 4) (num 28) (fun e => inst2 G e (var 0)) (by ipra_ring) prime (source.2 hd)
  exact ⟨A,ha,fun e w => ⟨j,read e w⟩⟩

theorem septic_square_slice_floor_at (p : PTm 1) (good : QuarticPrime (theory M x) p)
    (a : FamilyNetwork 1) (g : Generated M x)
    (hJ : le (two*a.r) (succ a.J) ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (c : PTm 1) (k : ZT 1)
    (columns : tableBounds V a.m (squareNetwork a p).Q b ∈ theory M x) :
    let z := squareNetwork a p
    let D := inertDegree p
    let A := fullNetwork z V b
    let W := tariffsAt A b
    let E := fullLabels A.m A.Q
    let T := records A.records E V G Z A.m A.Q b
    let Y := targets T A.records A.Q
    let r := width A.records A.Q
    let d := traceHeightSum Y r r
    let U := volume A.Q b A.m
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    enough (histogram A V) A.counts A.Q A.N ∈ theory M x →
    le (MinorBudget.total MinorBudget.chargeBody A.records W V A.Q) w ∈ theory M x →
    lt d (pw p a.r) ∈ theory M x →
    let R := A.changedRow (fillings T A.records A.Q) r d U L
    squareSliceSource a p (theory M x) b d L →
    (nonzero c ∈ theory M x → nonzero (entry R i) ∈ theory M x →
      selectorTariff p A.J D D (p+one) d (slotCost p A.Q b d) w A.fees
        (k - RationalPrimeValuation.value p c) ∈ theory M x) →
    atLeast p k (RationalArithmetic.multiply c (entry R i)) ∈ theory M x := by
  intro z D A W E T Y r d U hi fits count charge cut R source tariff
  obtain ⟨pos,initial⟩ := septic_square_slice_conditions (good.primality (maximal M x)) a b d L source
  exact septic_square_grid_floor p good a g hJ b hb i V G Z w L c k columns hi fits count charge
    cut pos initial tariff

/-- For a fixed prime the quartic test needs no extra hypothesis. -/
theorem septic_square_slice_floor {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (a : FamilyNetwork 1) (g : Generated M x)
    (hJ : le (two*a.r) (succ a.J) ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (L : PTm 2) (c : PTm 1) (k : ZT 1)
    (columns : tableBounds V a.m (squareNetwork a (num p₀)).Q b ∈ theory M x) :
    let p : PTm 1 := num p₀
    let z := squareNetwork a p
    let D := inertDegree p
    let A := fullNetwork z V b
    let W := tariffsAt A b
    let E := fullLabels A.m A.Q
    let T := records A.records E V G Z A.m A.Q b
    let Y := targets T A.records A.Q
    let r := width A.records A.Q
    let d := traceHeightSum Y r r
    let U := volume A.Q b A.m
    lt i A.words ∈ theory M x →
    tupleFits A.Q A.base A.records i ∈ theory M x →
    enough (histogram A V) A.counts A.Q A.N ∈ theory M x →
    le (MinorBudget.total MinorBudget.chargeBody A.records W V A.Q) w ∈ theory M x →
    lt d (pw p a.r) ∈ theory M x →
    let R := A.changedRow (fillings T A.records A.Q) r d U L
    squareSliceSource a p (theory M x) b d L →
    (nonzero c ∈ theory M x → nonzero (entry R i) ∈ theory M x →
      selectorTariff p A.J D D (p+one) d (slotCost p A.Q b d) w A.fees
        (k - RationalPrimeValuation.value p c) ∈ theory M x) →
    atLeast p k (RationalArithmetic.multiply c (entry R i)) ∈ theory M x := by
  exact septic_square_slice_floor_at (num p₀) (QuarticPrime.numeral (maximal M x) hp residue)
    a g hJ b hb i V G Z w L c k columns

#print axioms septic_square_slice_floor_at
#print axioms septic_square_slice_conditions
#print axioms septic_square_slice_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
