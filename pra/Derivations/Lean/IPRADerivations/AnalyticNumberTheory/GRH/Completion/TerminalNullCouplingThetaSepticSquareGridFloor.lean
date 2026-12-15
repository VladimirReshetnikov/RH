import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareOriginalJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelectorFloors

/-! # A changed-row estimate from rational grid values

The positive trace height test asks only for one integral table and
rational comparisons at the actual trace height. No exponential or
auxiliary algebra is part of that test. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gaps_bounded)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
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
open TerminalContext (Uses close)
open TerminalJetExponential (inertDegree)
open RationalPrimeValuation (nonzero)
open RationalPrimeSumFloor (atLeast)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open TerminalNullFrame.LiftDual
open ReplayLinear (tariffsAt)
open SiteRead (tableBounds fullNetwork fullLabels)
open GradeBudget (enough histogram)

variable {M : PRAModel} {x : M.V}

theorem septic_square_grid_floor {p₀ : ℕ} (hp : p₀.Prime)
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
    (le one d ∈ theory M x → squareGridMatch a p₀ (theory M x) b d L) →
    (le one d ∉ theory M x → ∀ e : PTm 1, degreeWord d U e d ∈ theory M x →
      integral p (RationalArithmetic.multiply (natCode (pw p (d+d))) (inst2 L e (var 0))) ∈ theory M x) →
    (nonzero c ∈ theory M x → nonzero (entry R i) ∈ theory M x →
      selectorTariff p A.J D D (p+one) d (slotCost p A.Q b d) w A.fees
        (k - RationalPrimeValuation.value p c) ∈ theory M x) →
    atLeast p k (RationalArithmetic.multiply c (entry R i)) ∈ theory M x := by
  intro p z D A W E T Y r d U hi fits count charge cut R pos initial tariff
  let Δ := [le (two*a.r) (succ a.J)]
  have ctx : Uses (theory M x) Δ := prepend hJ (by simp [Uses])
  have prime := num_prime (Γ := Δ) hp
  have unit := ModularArithmetic.prime_not_dvd_of_succ_power p two D prime Common.one_le_two
    ((ExponentialScales.inert_square p prime).eqTrans (Common.pw_two p).eqSymm)
  have routes := cyclotomic_routes { a with p := p, edges := positiveGaps two a.r }
    D D D prime (.eqRefl _) unit
  have test := septic_square_grid_comparison hp residue a g b d L cut pos initial
  exact comparison_product_floor z g (close (maximal M x) ctx prime) D D (p+one)
    (close (maximal M x) ctx (le_refl D))
    (close (maximal M x) ctx (TerminalJetExponential.inert p prime))
    (close (maximal M x) ctx routes.andE₁)
    (close (maximal M x) ctx (positive_gaps_bounded one a.r a.J
      (le_congr (.eqRefl _) (by ipra_ring) (item ctx 0))))
    b hb i V G Z w L c k columns hi fits count charge test tariff

#print axioms septic_square_grid_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
