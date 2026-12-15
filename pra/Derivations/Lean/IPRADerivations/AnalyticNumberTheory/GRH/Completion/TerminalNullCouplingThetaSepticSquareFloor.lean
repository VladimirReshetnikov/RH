import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelectorFloors

/-! # A changed-row estimate at quartic primes

Choose the weighted parameter and exponent program before the
coefficient target. A single simultaneous comparison then suffices
for the selector estimate. When the trace height is zero, only
the integral part of that comparison is used. -/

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
open MinorSubst (volume)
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

theorem septic_square_product_floor {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (a : FamilyNetwork 1) (g : Generated M x) (s t : PTm 1)
    (hJ : le (two*a.r) (succ a.J) ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x)
    (i V G Z w : PTm 1) (c : PTm 1) (k : ZT 1)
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
    ∃ m v : PTm 1, neg (dvd p m) ∈ theory M x ∧
      ∀ L : PTm 2,
        let R := A.changedRow (fillings T A.records A.Q) r d U L
        weightedSource z (theory M x) b d m (squareExponent a p b d s m v) L →
        (nonzero c ∈ theory M x → nonzero (entry R i) ∈ theory M x →
          selectorTariff p A.J D D (p+one) d (slotCost p A.Q b d) w A.fees
            (k - RationalPrimeValuation.value p c) ∈ theory M x) →
        atLeast p k (RationalArithmetic.multiply c (entry R i)) ∈ theory M x := by
  intro p z D A W E T Y r d U hi fits count charge cut
  let Δ := [le (two*a.r) (succ a.J)]
  have ctx : Uses (theory M x) Δ := prepend hJ (by simp [Uses])
  have prime := num_prime (Γ := Δ) hp
  have applyFloor (perm : z.permutation ∈ theory M x) (L : PTm 2) (test : comparison z (theory M x) b D d L) :=
    comparison_product_floor z g (close (maximal M x) ctx prime) D D (p+one)
      (close (maximal M x) ctx (le_refl D))
      (close (maximal M x) ctx (TerminalJetExponential.inert p prime)) perm
      (close (maximal M x) ctx (positive_gaps_bounded one a.r a.J
        (le_congr (.eqRefl _) (by ipra_ring) (item ctx 0))))
      b hb i V G Z w L c k columns hi fits count charge test
  by_cases hd : le one d ∈ theory M x
  · obtain ⟨m, _, v, _, hm, _, _, perm, _, compare⟩ :=
      septic_square_comparison hp residue a g d s t hd cut
    refine ⟨m, v, hm, ?_⟩
    intro L R src
    exact applyFloor perm L (compare b L src)
  · have unit := ModularArithmetic.prime_not_dvd_of_succ_power p two D prime Common.one_le_two
      ((ExponentialScales.inert_square p prime).eqTrans (Common.pw_two p).eqSymm)
    have routes := cyclotomic_routes { a with p := p, edges := positiveGaps two a.r }
      D D D prime (.eqRefl _) unit
    refine ⟨one, zero, close (maximal M x) ctx (ValuationMul.not_dvd_one prime.andE₁), ?_⟩
    intro L R src
    exact applyFloor (close (maximal M x) ctx routes.andE₁) L ⟨src.1,fun h => (hd h).elim⟩

#print axioms septic_square_product_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
