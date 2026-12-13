import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedAction

/-! Read both sides of a transition at the first column.
The successor is computed with the same weighted row as in
the charged residual, followed by the previous orbit. -/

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

open GaussianRationalFiberVandermonde (W)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalGeneratorReadback (readback value)
open TerminalIndexedMatrix (mul lift get compose refl lift_product assoc subst_lift subst_mul)

theorem first_read (B Z m i : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (mul (W B m) (lift Z m) m) i zero ≐
      value (read Z m) m (entry B i) := by
  have hm := le_trans (Common.one_le_succ _) hi
  refine Prf.eqTrans ?_ (readback _ _ _ _ hb hi)
  refine (right_map_cell _ _ _ _ _ _ _ hi hm).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hm).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hj] with [hm]
  ipra_scope j sh Δ shifting [Z,m]
  have u := (matrix_lookup Z' m' m' j zero hj hm).eqTrans (column_at Z' m' j hj).eqSymm
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) u).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem successor_read (B X m i j : PTm n) (hb : Γ ⊢[PRAAx] length B ≐ m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] value (read (orbit X m (succ j)) m) m (entry B i) ≐
      cell (mul (mul (W B m) (lift X m) m) (lift (orbit X m j) m) m) i zero := by
  refine (first_read _ _ _ _ hb hi).eqSymm.eqTrans ?_
  have e : Γ ⊢[PRAAx] orbit X m (succ j) ≐ product X (orbit X m j) m :=
    TerminalIndexedLattice.advance _ _ _ _
  ipra_rw [e] using [subst_lift,subst_mul]
  have hm := le_trans (Common.one_le_succ _) hi
  exact (get (compose (refl (W B m) m) (lift_product X (orbit X m j) m)) hi hm).eqTrans
    (get (assoc _ _ _ _) hi hm).eqSymm

#print axioms successor_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
