import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumDual

/-! Produce both arithmetic and size tests for the actual rational
companion from a single coefficient packet in increasing order. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize positive_form)
open RationalArgmin (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric
  distance_radius_mono distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power power_succ power_zero qone)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedMatrixAlgebra (matId matId_at rightMap_id_right rightMap_canonical)
open SpreadMatrixTrace (same read chain flip pre post assoc trace_eq cyclic tr diagonal diagonal_at)
open TerminalLatticePolynomial (inversePair subst_inversePair)
open TerminalIndexedMatrix (mul lift subst_lift subst_mul)
open TerminalIndexedCompanion (unit)
open RationalGaussianEmbedding (embed)

open GaussianCharacteristicFactorBounds (entryBounds rowBounds entry_bound_at subst_entryBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianFactorBudget (power_monotone_length)
open TerminalGeneratorHankel (images power_at)

open TerminalIndexedCompanion (companion bit lookup next_column last_column subst_companion)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexedColumn (compose_at)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalLatticeChart (integerMoments)
open GaussianRationalSeparatedDeflation (separation)

open private bit_delta from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedCompanion
open private delta_bound from IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareInverse
open RationalArithmetic (select_one select_zero)
open RationalIntegerNormalization (normalize_unit_denominator)

def coefficientPacket (P m C : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  (denominatorOf (entry (Syn.shift P) (var 0)) ≐ one ⋏
   bounded (embed (entry (Syn.shift P) (var 0))) (Syn.shift C) one))

ipra_subst coefficientPacket [Syn.shift_subst,Syn.subst_shift]

theorem bit_integer (i j : PTm n) : Γ ⊢[PRAAx] denominatorOf (bit i j) ≐ one := by
  ipra_by_cases h : i ≐ j
  · exact (congrSucc (congrSnd (select_one _ _ _ (eqb_of_eq h)))).eqTrans (normalize_unit_denominator _)
  · exact (congrSucc (congrSnd (select_zero _ _ _ (eqb_of_ne h)))).eqTrans (normalize_unit_denominator _)

theorem companion_entry (P m C i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] coefficientPacket P m C) :
    Γ ⊢[PRAAx] denominatorOf (cell (companion P m) i j) ≐ one ⋏
      bounded (cell (lift (companion P m) m) i j) (one+C) one := by
  have a := lookup P m i j hi hj
  have b := matrix_lookup (companion P m) m m i j hi hj
  ipra_by_cases last : succ j ≐ m with *
  · ipra_specialize h at i as v with [hi] using [coefficientPacket]
    have e := a.eqTrans (select_one _ _ _ (eqb_of_eq last))
    exact .andI ((congrSucc (congrSnd e)).eqTrans v.andE₁)
      (bound_congr (b.eqTrans (RationalGaussianEmbedding.embed_congr e)).eqSymm (.eqRefl _) (.eqRefl _)
        (bounded_radius_mono_one (le_add_left _ _) v.andE₂))
  · have e := a.eqTrans (select_zero _ _ _ (eqb_of_ne last))
    exact .andI ((congrSucc (congrSnd e)).eqTrans (bit_integer _ _))
      (bound_congr (b.eqTrans ((RationalGaussianEmbedding.embed_congr e).eqTrans
        (bit_delta _ _))).eqSymm (.eqRefl _) (.eqRefl _)
        (bounded_radius_mono_one (le_add_right _ _) (delta_bound _ _)))

theorem companion_entries (P m C : PTm n) (h : Γ ⊢[PRAAx] coefficientPacket P m C) :
    Γ ⊢[PRAAx] integerMatrix (companion P m) m ⋏ entryBounds (lift (companion P m) m) m (one+C) := by
  refine .andI ?_ ?_
  · unfold integerMatrix RationalDeterminantPrimeIntegral.integerRow
    ipra_enter [hi,hj] with [h]
    exact (companion_entry _ _ _ _ _ hi hj h).andE₁
  · unfold entryBounds rowBounds
    ipra_enter [hi,hj] with [h] using [subst_lift]
    exact (companion_entry _ _ _ _ _ hi hj h).andE₂

#print axioms companion_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
