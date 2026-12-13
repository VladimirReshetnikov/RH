import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMoments

/-! A power of the charged action is represented by its first column.
Evaluate this column as a descending polynomial on the generator
samples and take the mixed moments. Their errors depend only on the
coefficient sizes and the pure moment errors. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (product_lookup scalarDot scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalGeneratorReadback (value readback)
open TerminalLatticeChart (delay_at observed forecast window window_at delayed_perturb)
open TerminalTraceRecovery (at_matrix)

def body : PTm 2 :=
  let A := fstT (var 1)
  let B := sndT (var 1)
  let z := entry (fstT A) (var 0)
  qmul (power z (sndT A)) (value (fstT B) (sndT B) z)

def moment (B Z m i : PTm n) :=
  GaussianRationalFiniteSum.sum body m (pairT (pairT B i) (pairT (read Z m) m))

def exactMoment (T Z m i : PTm n) := cell (product (hankel T m) Z m) i zero

ipra_subst moment
ipra_subst exactMoment

theorem term_at (B P m i j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (pairT (pairT B i) (pairT P m)) ≐
      qmul (power (entry B j) i) (value P m (entry B j)) := by
  ipra_eval [body]

theorem column_at (Z m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (column (read Z m) m) j zero ≐ embed (cell Z j zero) :=
  (TerminalIndexedColumn.at_first (TerminalTraceRecovery.reverse Z m) hj).eqTrans
    (matrix_lookup Z m m j zero hj (le_trans (Common.one_le_succ _) hj))

theorem analytic (B Z m i : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (forecast B (read Z m) m zero) i zero ≐ moment B Z m i := by
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_trans (Common.one_le_succ _) hi)).eqTrans ?_
  unfold scalarDot moment
  ipra_qsum_congr [hj] with [hb,hi]
  ipra_scope j sh Δ shifting [B,Z,m,i]
  have e := delay_at B' m' zero i' j hi hj
  ipra_rw [add_zero i'] at e
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr e
    (readback B' (read Z' m') m' j hb hj)).eqTrans (term_at _ _ _ _ _).eqSymm)

theorem arithmetic (T Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (observed T (read Z m) m zero) i zero ≐ embed (exactMoment T Z m i) := by
  have hm := le_trans (Common.one_le_succ _) hi
  refine (right_map_cell _ _ _ _ _ _ _ hi hm).eqTrans
    (Prf.eqTrans ?_ ((product_cell_embedding _ _ _ _ _ hi hm).eqTrans
      (product_lookup _ _ _ _ _ hi hm)).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hj] with [hi,hm]
  ipra_scope j sh Δ shifting [T,Z,m,i]
  have e := window_at T' m' zero i' j hi (le_of_lt hj)
  ipra_rw [zero_add j] at e
  have u := (matrix_lookup (window T' m' zero) m' m' i' j hi hj).eqTrans
    ((embed_congr e).eqTrans (at_matrix T' m' i' j hi hj).eqSymm)
  have v := (column_at Z' m' j hj).eqTrans (matrix_lookup Z' m' m' j zero hj hm).eqSymm
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr u v).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem comparison (B T Z m N C D i : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) (hN : Γ ⊢[PRAAx] le (m+m) N) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] small (read Z m) m C) (e : Γ ⊢[PRAAx] tracks B T m N D) :
    Γ ⊢[PRAAx] distanceBounded (moment B Z m i) (embed (exactMoment T Z m i)) (m*C) D := by
  have k : Γ ⊢[PRAAx] le (i+(zero+m)) N := by ipra_le sl (le_of_lt hi) + sl hN
  exact distance_congr (analytic B Z m i hb hi) (arithmetic T Z m i hi) (.eqRefl _) (.eqRefl _)
    (delayed_perturb _ _ _ _ _ _ _ _ _ hb hi k hD h e)

#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
