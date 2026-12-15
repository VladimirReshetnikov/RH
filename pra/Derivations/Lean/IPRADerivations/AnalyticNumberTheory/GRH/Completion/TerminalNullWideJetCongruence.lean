import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetPrices
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetFactorial

/-! Across all live rows it suffices to recover an integral multiple at precision νₚ(d!). -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis

export RationalPrimeDivisibility (price_of_residue price_of_multiple)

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
open Products (fact)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (factorial_terms_at exponents_at)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def rowResidues (Ω : Set (Fm PTm 1)) (b S V r : PTm 1)
    (F : PTm 2) (Z : PTm 3) (J : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (TerminalFillingKronecker.totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    let t := RationalFiniteFubini.row (second F Z) i J (var 0)
    let c := inst2 (slotFactor a.Q b V r) i (var 0)
    ∃ y : PTm 1, integral a.p y ∈ Ω ∧
      agreesAt a.p (val a.p (fact d)) t (multiply (natCode c) y) ∈ Ω

theorem prices_of_residues (b S V r : PTm 1) (F : PTm 2) (Z : PTm 3) (J : PTm 1)
    (hp : prime a.p ∈ theory M x) (data : a.rowResidues (theory M x) b S V r F Z J) :
    a.rowPrices (theory M x) b S V r F Z J := by
  intro i hi live degree
  obtain ⟨y,hy,eq⟩ := data i hi live degree
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend degree (prepend hy (prepend eq nil)))
  have bound := slot_precision a.p a.Q b V r i (item ctx 0) (item ctx 1)
  exact close (maximal M x) ctx (price_of_multiple _ _ _ _ _ (item ctx 0)
    (RationalFiniteSum.sum_well_formed _ _ _) (item ctx 2) bound (item ctx 3))

#print axioms prices_of_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
