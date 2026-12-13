import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionCells

/-! Read the ordinary polynomial column and the divided derivative row of the same matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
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

theorem divided_column (j N x : PTm n) :
    Γ ⊢[PRAAx] column (first (slotPolynomial Q b S V r) (dividedMatrix Q b V r Z)) j N x ≐
      column (first (slotScalar b S V r) Z) j N x := by
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT]
  rw [← GaussianRationalFubini.column_body_at,← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm)
  exact ordinary_column_cell Q b S V r Z _ _ _

theorem divided_row (F : PTm 2) (i J x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (second F (dividedMatrix Q b V r Z)) i J x ≐
      multiply (inverseNat (inst2 (slotFactor Q b V r) i x)) (RationalFiniteFubini.row (second F Z) i J x) := by
  refine Prf.eqTrans ?_ (sum_homogeneous (rowBody (second F Z)) J
    (inverseNat (inst2 (slotFactor Q b V r) i x)) (pairT i x))
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inverseNat,subst_inst2]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry (second F (dividedMatrix Q b V r Z)) _ _ _).eqTrans
    (Prf.eqTrans ?_ (scaled_term (rowBody (second F Z)) _ _ _).eqSymm)
  refine (ordinary_row_cell Q b V r Z F _ _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
  exact (row_entry (second F Z) _ _ _).eqSymm

#print axioms divided_column
#print axioms divided_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
