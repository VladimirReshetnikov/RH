import IPRADerivations.Foundations.GeneratedModels.Derivations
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
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open RationalNaturalFractions (undivided)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalRateAccount (item)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalArithmetic (multiply multiply_guard)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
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
  have ctx := ipra_uses [hp, prices i hi live degree]
  have pos := slot_factor_positive (Γ := []) a.Q b V r i (var 0 : PTm 1)
  have eq := undivided c t pos (RationalFiniteSum.sum_well_formed _ _ _)
  refine ⟨y,a.integral_powered D I P y ?_ ?_,of_derivation (M := M) (x := x) .nil eq.eqSymm⟩
  · exact of_derivation (M := M) (x := x) .nil (multiply_guard _ _)
  · exact of_derivation ctx (RationalPrimeDivisibility.quotient_integral a.p c t y (item ctx 0) pos.wk.wk
      (multiply_guard _ _) eq.wk.wk (item ctx 1))

#print axioms action_of_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
