import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicLiteral

/-! Encode the first column of a rational matrix as signed integers
at one positive denominator. Apply this to the product of the
integer Hankel matrix and the ascending coefficient column. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open RationalSupMetric (normalizedList coordinate commonDenominator commonDenominator_one_le
  subst_commonDenominator subst_normalizedList)
open TerminalTraceRecovery (hankel subst_hankel signed vector subst_vector)
open RationalMatrixProductDeterminant (product subst_product)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalMatrixClearingBounds (cleared_representation)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiberVandermonde (table_length)
open RationalGaussianEmbedding (embed embed_congr)
open TerminalLatticeJoint (exact_well_formed exact_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numeratorBody : PTm 2 := cell (var 1) (var 0) zero
def numerators (B m : PTm n) := sequence numeratorBody m (normalizedList B one)
def rationalColumn (T H m : PTm n) := product (hankel T m) (vector H m) m
ipra_subst numerators
ipra_subst rationalColumn

theorem numerator_at (B m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] ZT.eq (signed (numerators B m) i) (coordinate (entry (normalizedList B one) i) zero) := by
  have e : Γ ⊢[PRAAx] entry (numerators B m) i ≐ cell (normalizedList B one) i zero := by
    refine (sequence_decode numeratorBody (x := normalizedList B one) hi).eqTrans ?_
    ipra_eval [numeratorBody]
  exact (congrAdd (congrFst e) (.eqRefl _)).eqTrans (congrAdd (.eqRefl _) (congrSnd e).eqSymm)

theorem clear_at (B m i : PTm n) (len : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (h : Γ ⊢[PRAAx] wellFormed (cell B i zero)) :
    Γ ⊢[PRAAx] normalize (signed (numerators B m) i) (commonDenominator B one) ≐ cell B i zero := by
  have d := commonDenominator_one_le (Γ := Γ) B one
  have e := ZT.toZ_eq (numerator_at B m i hi)
  have r := cleared_representation B one i zero (lt_congr (.eqRefl _) len.eqSymm hi) (le_refl one)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ d) h
    (normalize_preserves_value _ _ d) r d d ?_
  exact ZT.derive (by simp only [ZT.toZ_mul,e])

theorem read_column (T H m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    let B := rationalColumn T H m
    Γ ⊢[PRAAx] embed (normalize (signed (numerators B m) i) (commonDenominator B one)) ≐
      cell (TerminalTraceRecovery.moments T H m) i zero :=
  (embed_congr (clear_at _ _ _ (table_length _ _ _ _) hi (exact_well_formed _ _ _ _ hi))).eqTrans
    (exact_entry _ _ _ _ hi)

#print axioms numerator_at
#print axioms clear_at
#print axioms read_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
