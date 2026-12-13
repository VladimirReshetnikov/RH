import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMoments

/-! A finer list of generator samples can verify a longer integer
trace table. Its rounded prefix recovers exactly the same coefficients,
without requiring equality of the coarse and fine samples themselves. -/

set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup W W_lookup weight_upper)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qadd qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPowerAlgebra (power_add qmul_commutative)
open GaussianRationalReciprocal (power bound_congr bounded_product_one_right)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open TerminalGeneratorCoefficients (column small coefficient_at)
open TerminalGeneratorHankel (images close power_at)
open TerminalGeneratorResidual (prediction)
open TerminalIndexedMatrix (mul)
open TerminalTraceGenerator (pure powers)
open TerminalTraceRecovery (trace subst_trace modulus subst_modulus)
open TerminalTraceSamples (total)

open TerminalTraceRecovery (signed)
open RationalIntegerNormalization (normalize normalize_integer integerCode_congr)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalSeparatedDeflation (separation)
open TerminalGeneratorSide (generator)

private theorem track_read (U T m L i D : PTm n) (hD : Γ ⊢[PRAAx] le (num 4) D)
    (hi : Γ ⊢[PRAAx] lt i L)
    (h : Γ ⊢[PRAAx] distanceBounded (total U m i) (embed (trace T i)) one D) :
    Γ ⊢[PRAAx] trace (TerminalTraceSamples.samples U m L) i ≐ trace T i := by
  have e : Γ ⊢[PRAAx] normalize (signed T i) one ≐ trace T i :=
    normalize_integer (signed T i) (signed T i) one (le_refl one) (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))
  have b := distance_radius_mono_den (by ipra_pos) hD h
  have p := TerminalTraceRounding.quarter (total U m i) (signed T i) (distance_congr (.eqRefl _) (embed_congr e.eqSymm)
    (.eqRefl _) (.eqRefl _) b)
  refine integerCode_congr (ZT.derive ?_)
  exact (ZT.toZ_eq (TerminalTraceSamples.at_sample U m L i hi)).trans (ZT.toZ_eq p)

theorem tracking_prefix (A T m N D : PTm n)
    (hD : Γ ⊢[PRAAx] le (num 4) D) (hN : Γ ⊢[PRAAx] le (m+m) N)
    (e : Γ ⊢[PRAAx] tracks A T m N D) :
    Γ ⊢[PRAAx] extendsTrace (TerminalTraceGenerator.powers A m) T m := by
  unfold extendsTrace
  ipra_enter [hi] with [hD,hN,e]
  ipra_scope i sh Δ shifting [A,T,m,N,D]
  ipra_specialize e at i as d with [le_trans (le_of_lt hi) hN] using [tracks]
  exact track_read (pure A' m') T' m' (m'+m') i D' hD hi d

theorem tracking_close (A T m N D : PTm n) (hN : Γ ⊢[PRAAx] le (m+m) N)
    (e : Γ ⊢[PRAAx] tracks A T m N D) (h : Γ ⊢[PRAAx] extendsTrace (TerminalTraceGenerator.powers A m) T m) :
    Γ ⊢[PRAAx] close A m D := by
  unfold close
  ipra_enter [hi] with [hN,e,h]
  ipra_scope i sh Δ
  ipra_specialize e at i as d with [le_trans (le_of_lt hi) hN] using [tracks]
  exact distance_congr (.eqRefl _) (embed_congr (extend_at h hi).eqSymm) (.eqRefl _) (.eqRefl _) d

theorem fine_generator (A T m N D H Q : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hH : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images A m H) (s : Γ ⊢[PRAAx] separation A Q)
    (pay : Γ ⊢[PRAAx] le (TerminalGeneratorRank.denominator m H Q) D)
    (hD : Γ ⊢[PRAAx] le (num 4) D) (hN : Γ ⊢[PRAAx] le (m+m) N)
    (e : Γ ⊢[PRAAx] tracks A T m N D) :
    Γ ⊢[PRAAx] generator A m H Q D D ⋏ TerminalTraceGenerator.relation A m ≐ modulus T m := by
  have ext := tracking_prefix _ _ _ _ _ hD hN e
  have ok := tracking_close _ _ _ _ _ hN e ext
  refine .andI ?_ (same_modulus _ _ _ ext)
  unfold generator
  exact .andI ha (.andI hH (.andI hQ (.andI h (.andI s (.andI pay (.andI ok (le_refl _)))))))

#print axioms tracking_prefix
#print axioms fine_generator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
