import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialValuation

/-! The order of the total degree factorial supplies one precision for every slot factorial at that degree. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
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

theorem slot_precision (p Q b V r i : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) :
    let d := traceHeightSum V r r
    let U := slotCount Q b
    (Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i U) U ≐ d) →
      (Γ ⊢[PRAAx] le (val p (inst2 (slotFactor Q b V r) i (var 0))) (val p (fact d))) := by
  intro d U degree
  unfold slotFactor
  rw [factorial_terms_at,exponents_at]
  simp only [slot_inst]
  have eq := (ValuationMul.val_congr p (congrAp2 factF degree.eqSymm (.eqRefl zero))).eqTrans
    (multinomial_valuation _ _ _ hp)
  exact le_congr (.eqRefl _) eq.eqSymm (le_add_right _ _)

#print axioms slot_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
