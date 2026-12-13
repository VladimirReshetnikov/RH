import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumScalar

/-! Use the same polynomial test on the initial generator observations.
Here only powers below twice the degree are stored. The numerical
witnesses are rounded by the original sample program. -/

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

open TerminalGeneratorHankel (close)
open TerminalGeneratorSchedule (traces)
open TerminalLatticeChart (round_integer)
open TerminalTraceGenerator (pure)
open TerminalGeneratorBounds (height)

def coarsePrecision (m C H Q L : PTm n) :=
  spectralDemand m (one+C) H Q (m+m) (num 4+L)
ipra_subst coarsePrecision

theorem close_of_integer (B m L : PTm n) (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] integerMoments B m (m+m) (num 4+L)) :
    Γ ⊢[PRAAx] close B m L := by
  unfold close
  ipra_enter [hi] with [hl,h]
  ipra_scope i sh Δ shifting [B,m]
  have t := le_of_lt hi
  ipra_specialize h at i as v with [t] using [integerMoments]
  have u := TerminalTraceSamples.at_sample (pure B' m') m' (m'+m') i hi
  exact distance_congr (.eqRefl _) (RationalGaussianEmbedding.embed_congr
    (RationalIntegerNormalization.integerCode_congr u).eqSymm) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den hl (le_add_left _ _) (round_integer _ _ (le_add_right _ _) v))

theorem traces_of_roots (P B m C H Q L : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q) (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q)
    (c : Γ ⊢[PRAAx] coefficientPacket P m C)
    (e : Γ ⊢[PRAAx] rootTests P B m (coarsePrecision m C H Q L)) :
    Γ ⊢[PRAAx] traces B m H Q L :=
  .andI hb (.andI hh (.andI hq (.andI h (.andI sep (close_of_integer B m L hl
    (integer_of_roots P B m C H Q (m+m) (num 4+L) hb hh hq (le_trans hl (le_add_left _ _)) h sep c e))))))

theorem tuple_traces (P X F m k C R Q L : PTm n)
    (hr : Γ ⊢[PRAAx] le one R) (hq : Γ ⊢[PRAAx] le one Q) (hl : Γ ⊢[PRAAx] le one L)
    (hx : Γ ⊢[PRAAx] TerminalGeneratorImages.caps X m k R)
    (hf : Γ ⊢[PRAAx] TerminalGeneratorImages.marks X F m k Q)
    (c : Γ ⊢[PRAAx] coefficientPacket P m C)
    (e : Γ ⊢[PRAAx] rootTests P (TerminalGeneratorImages.images X m k R Q) m
      (coarsePrecision m C (TerminalGeneratorBounds.height k R Q) Q L)) :
    Γ ⊢[PRAAx] traces (TerminalGeneratorImages.images X m k R Q) m (TerminalGeneratorBounds.height k R Q) Q L := by
  refine traces_of_roots P (TerminalGeneratorImages.images X m k R Q) m C (TerminalGeneratorBounds.height k R Q) Q L (TerminalGeneratorImages.count X m k R Q)
    (Common.one_le_mul _ _ (TerminalGeneratorBounds.positive _ _ _) hr) hq hl ?_
    (TerminalGeneratorImages.distinct X F m k R Q hr hq hx hf) c e
  unfold images
  ipra_enter [hi] with [hx]
  exact TerminalGeneratorImages.size _ _ _ _ _ _ hx hi

#print axioms traces_of_roots
#print axioms tuple_traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
