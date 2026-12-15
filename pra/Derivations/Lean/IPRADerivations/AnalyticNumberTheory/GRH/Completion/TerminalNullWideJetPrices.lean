import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentIntegral

/-! Only the factorial valuation of each live row is required for the ordinary action at any precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (undivided)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (factorialTerms)
open TerminalFillingPolynomialProduct (fillingHorizon)
open TerminalJetChain (pairing multiply_at)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalPrimeValuation (subst_nonzero subst_value)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalArithmetic (multiply multiply_guard)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Valuation (val)
local notation "ν" => RationalPrimeValuation.value
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalJetDivisibility (coefficient)
open TerminalJetChain (second)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def rowPrices (Ω : Set (Fm PTm 1)) (b S V r : PTm 1)
    (F : PTm 2) (Z : PTm 3) (J : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (TerminalFillingKronecker.totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    let t := RationalFiniteFubini.row (second F Z) i J (var 0)
    let c := inst2 (slotFactor a.Q b V r) i (var 0)
    (nonzero t ⟶ zle (ZT.ofNat (val a.p c)) (ν a.p t)) ∈ Ω

theorem action_of_prices (D I b S V r P : PTm 1) (F : PTm 2) (Z : PTm 3) (J : PTm 1)
    (hp : prime a.p ∈ theory M x) (prices : a.rowPrices (theory M x) b S V r F Z J) :
    a.ordinaryAction D I (theory M x) b S V r P F Z J := by
  intro i hi live degree
  let t := RationalFiniteFubini.row (second F Z) i J (var 0)
  let c := inst2 (slotFactor a.Q b V r) i (var 0 : PTm 1)
  let y := multiply (inverseNat c) t
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend (prices i hi live degree) nil)
  have pos := slot_factor_positive (Γ := []) a.Q b V r i (var 0 : PTm 1)
  have eq := undivided c t pos (RationalFiniteSum.sum_well_formed _ _ _)
  refine ⟨y,a.integral_powered D I P y ?_ ?_,close (maximal M x) nil eq.eqSymm⟩
  · exact close (maximal M x) nil (multiply_guard _ _)
  · exact close (maximal M x) ctx (RationalPrimeDivisibility.quotient_integral a.p c t y (item ctx 0) pos.wk.wk
      (multiply_guard _ _) eq.wk.wk (item ctx 1))

#print axioms action_of_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
