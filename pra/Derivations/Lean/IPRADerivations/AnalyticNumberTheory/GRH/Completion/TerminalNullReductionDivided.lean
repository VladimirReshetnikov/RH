import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionFactorial

/-! Divide the coefficient matrix by the factorial of each slot exponent vector. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

variable (Q b S V r : PTm 1)

def slotFactor : PTm 2 :=
  let d := traceHeightSum V r r
  let U := slotCount Q b
  factorialTerms (exponents d U) U

def slotScalar : PTm 2 :=
  let x := var 1
  fstT (coefficient (inst1 (slotFilling b S V r) x) (inst1 r x)
    (inst1 (traceHeightSum V r r) x) (var 0))

def dividedMatrix (Z : PTm 3) : PTm 3 :=
  multiply (inverseNat (inst2 (slotFactor Q b V r) (var 0) (var 2))) Z

theorem slot_scalar_at (i x : PTm n) :
    inst2 (slotScalar b S V r) i x =
      fstT (coefficient (inst1 (slotFilling b S V r) x) (inst1 r x)
        (inst1 (traceHeightSum V r r) x) i) := by
  simp only [slotScalar,inst2,subst_fstT,TerminalJetDivisibility.subst_coefficient,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem divided_at (Z : PTm 3) (i j x : PTm n) :
    inst3 (dividedMatrix Q b V r Z) i j x =
      multiply (inverseNat (inst2 (slotFactor Q b V r) i x)) (inst3 Z i j x) := by
  simp only [dividedMatrix,inst3,subst_multiply,subst_inverseNat,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem slot_factor_positive (i x : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (slotFactor Q b V r) i x) := by
  unfold slotFactor
  rw [factorial_terms_at]
  exact multi_factorial_positive _ _

theorem slot_polynomial_at (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (slotPolynomial Q b S V r) i x ≐
      multiply (natCode (inst2 (slotFactor Q b V r) i x)) (inst2 (slotScalar b S V r) i x) := by
  unfold slotPolynomial slotFactor
  rw [polynomial_at,coordinates_at,factorial_terms_at,slot_scalar_at]
  exact (coefficient_factorial _ _ _ _ _).eqSymm

#print axioms slot_scalar_at
#print axioms divided_at
#print axioms slot_factor_positive
#print axioms slot_polynomial_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
