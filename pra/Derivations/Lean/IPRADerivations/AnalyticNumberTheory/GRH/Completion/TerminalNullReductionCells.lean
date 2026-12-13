import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionDivided

/-! Individual entries of the coefficient contraction and the divided row action. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open RationalGaussianRealPart (embed_congr)
open RationalGaussianEmbedding (embed_zero scalarZero)
open RationalArithmetic (recode recode_guard multiply subst_multiply)
open RationalNormalForm (normalize_fixed_point)
open RationalAlgebra (multiply_add multiply_negative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open SpreadCodedPAdicIntegrality (sDivisible_congr sDivisible_multiply sDivisible_congr_exp)
open RationalSupMetric (denominatorOf)
open RationalFiniteFubini (column)
open GaussianRationalFubini (columnBody column_entry)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalArithmetic (multiply_guard)
open RationalNormalForm (normalize_well_formed)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalGaussianEmbedding (scalarOne)
open RationalSumConstants (multiply_one_right)
open RationalIntegerNormalization (subst_normalize)
open TerminalJetDivisibility (multiFact multiFact_succ subst_multiFact exponents exponents_at
  factorialTerms factorial_terms_at coordinate coefficient coordinates coordinates_at)
open LeanProofs.IPRA.Probability.SortingBound (fact_pos)
open TerminalJetChain (first first_at second second_at polynomial_at)
open TerminalFillingTraceLabelCounts (degreeCounts)
open GaussianRationalFubini (rowBody row_entry)
open RationalFiniteFubini (row)
open TerminalNullFrame.FamilyNetwork (slotPolynomial)
open RationalSumLinearity (sum_homogeneous scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (Q b S V r : PTm 1) (Z : PTm 3)

theorem ordinary_column_cell (i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (first (slotPolynomial Q b S V r) (dividedMatrix Q b V r Z)) i j x ≐
      inst3 (first (slotScalar b S V r) Z) i j x := by
  rw [first_at,first_at,divided_at]
  exact (multiply_congr (slot_polynomial_at Q b S V r i x) (.eqRefl _)).eqTrans
    (cancel_scalar_pair _ _ _ (slot_factor_positive Q b V r i x))

theorem ordinary_row_cell (F : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (second F (dividedMatrix Q b V r Z)) i j x ≐
      multiply (inverseNat (inst2 (slotFactor Q b V r) i x)) (inst3 (second F Z) i j x) := by
  rw [second_at,second_at,divided_at]
  exact multiply_associative _ _ _

#print axioms ordinary_column_cell
#print axioms ordinary_row_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
