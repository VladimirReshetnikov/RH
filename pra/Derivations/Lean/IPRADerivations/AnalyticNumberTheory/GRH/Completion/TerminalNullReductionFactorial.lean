import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainPower

/-! Cancel the slot factorial over the rationals before reduction at the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multi_factorial_positive (A N : PTm n) :
    Γ ⊢[PRAAx] le one (multiFact A N) := by
  ipra_induct_upto N using [subst_multiFact]
  · exact le_congr (.eqRefl _) (prod_zero _ _).eqSymm (le_refl _)
  · ipra_step [ih,_hi] using [subst_multiFact]
    exact le_congr (.eqRefl _) (multiFact_succ _ _).eqSymm (Common.one_le_mul _ _ ih (fact_pos _))

def inverseNat (d : PTm n) := normalize (ZT.ofNat one) d
ipra_subst inverseNat [subst_normalize,ZT.subst_ofNat]

theorem inverse_nat (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] multiply (natCode d) (inverseNat d) ≐ scalarOne := by
  refine (scale_fraction d one d hd).eqSymm.eqTrans ?_
  exact (normalize_integer _ (ZT.ofNat one) _ hd (by ipra_lc)).eqTrans
    (normalize_integer _ _ _ (le_refl _) (by ipra_lc)).eqSymm

theorem cancel_scalar_pair (d x y : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] multiply (multiply (natCode d) x) (multiply (inverseNat d) y) ≐ multiply x y :=
  (TerminalJetChain.shuffle _ _ _ _).eqTrans
    ((multiply_congr (inverse_nat d hd) (.eqRefl _)).eqTrans
      ((multiply_commutative _ _).eqTrans (multiply_one_right _ (multiply_guard _ _))))

#print axioms multi_factorial_positive
#print axioms inverse_nat
#print axioms cancel_scalar_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
