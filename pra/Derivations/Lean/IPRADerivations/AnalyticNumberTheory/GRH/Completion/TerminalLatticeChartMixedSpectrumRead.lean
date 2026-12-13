import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumCoarse

/-! The rounded moments in the actual modulus solver agree with
the traces of powers of the integer companion as Gaussian values. -/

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

open RationalArithmetic (recode)
open RationalIntegerNormalization (integerCode integerCode_congr normalize_integer)
open RationalGaussianEmbedding (embed_recode embed_congr)
open TerminalTraceGenerator (pure powers)
open TerminalTraceRecovery (trace)
open TerminalTraceSamples (total)

theorem read_integer (z x : PTm n) (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (e : Γ ⊢[PRAAx] distanceBounded z (embed x) one (num 4)) :
    Γ ⊢[PRAAx] embed (integerCode (TerminalTraceRounding.nearest z)) ≐ embed x := by
  have v := embed_recode (Γ := Γ) x
  unfold recode at v
  ipra_rw [hx] at v
  have t := TerminalTraceRounding.quarter z (numeratorOf x)
    (distance_congr (.eqRefl _) v.eqSymm (.eqRefl _) (.eqRefl _) e)
  have u := normalize_integer (Γ := Γ) (numeratorOf x) (numeratorOf x) one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))
  exact (embed_congr ((integerCode_congr t).eqTrans u.eqSymm)).eqTrans v

theorem coarse_at (P B m C H Q L j : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q)
    (c : Γ ⊢[PRAAx] coefficientPacket P m C)
    (e : Γ ⊢[PRAAx] rootTests P B m (coarsePrecision m C H Q L)) (hj : Γ ⊢[PRAAx] lt j (m+m)) :
    Γ ⊢[PRAAx] embed (trace (powers B m) j) ≐ embed (whole (companion P m) m j) := by
  have t := companion_entries P m C c
  have d := dual_data B m H Q hb hh hq h sep
  have hd : Γ ⊢[PRAAx] le one (num 4+L) := le_trans (by ipra_pos : Γ ⊢[PRAAx] le one (num 4))
    (le_add_right _ _)
  have u : Γ ⊢[PRAAx] le one (coarsePrecision m C H Q L) :=
    Common.one_le_mul _ _ (Common.one_le_succ _) hd
  have v := eigen_of_roots P B m _ hb u e
  have z := trace_error _ _ _ _ _ _ _ _ _ _ u t.andE₂ d.andE₂ d.andE₁ v h (le_of_lt hj)
  have a := distance_radius_mono _ _ _ _ _ _ u hd (spectral_final _ _ _ _ _ _ (le_of_lt hj)) z
  have r := TerminalTraceSamples.at_sample (pure B m) m (m+m) j hj
  exact (embed_congr (integerCode_congr r)).eqTrans (read_integer _ _ (whole_integer _ _ _ t.andE₁)
    (distance_radius_mono_den (by ipra_pos) (le_add_right _ _) a))

#print axioms read_integer
#print axioms coarse_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
