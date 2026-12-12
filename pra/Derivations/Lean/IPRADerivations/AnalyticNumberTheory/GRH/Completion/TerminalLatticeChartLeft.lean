import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartAdjugate

/-! Solve on the transposed rational chart. This produces an
integral left multiplier and its explicit scalar denominator without
requiring an inverse identity as part of the chart data. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianVandermondeCompletionElimination (delta_symm)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow subst_integralMatrix)
open RationalGaussianEmbedding (embed_congr)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalIndexSplit (scaleMatrix subst_scaleMatrix)
open TerminalIndexedMatrix (mul lift sameRow subst_mul subst_lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (C m : PTm n) := determinant (transpose C m m) m
def left (C m : PTm n) := transpose (adj (transpose C m m) m) m m
ipra_subst cost [subst_transpose,subst_determinant]
ipra_subst left [subst_transpose,subst_adj]

theorem integral_transpose (p A m : PTm n) (a : Γ ⊢[PRAAx] integralMatrix p A m) :
    Γ ⊢[PRAAx] integralMatrix p (transpose A m m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [a] using [subst_integralMatrix,subst_transpose]
  exact TerminalLocalCoefficient.transfer _ (transpose_lookup _ _ _ _ _ hi hj) (at_cell a hj hi)

theorem integral_left (p C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (cost C m)) (hc : Γ ⊢[PRAAx] integralMatrix p C m) :
    Γ ⊢[PRAAx] integralMatrix p (left C m) m :=
  integral_transpose _ _ _ (integral_adj _ _ _ hp hn (integral_transpose _ _ _ hc))

private theorem exchange (A C m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] scalarDot (lift (transpose A m m) m) (lift C m) m i j ≐
      scalarDot (lift (transpose C m m) m) (lift A m) m j i := by
  unfold scalarDot
  ipra_qsum_congr [hk] with [hi,hj] using [subst_lift,subst_transpose]
  ipra_scope k sh Δ shifting [A,C,m]
  have a := (matrix_lookup (transpose A' m' m') m' m' _ _ hi hk).eqTrans
    ((embed_congr (transpose_lookup _ _ _ _ _ hi hk)).eqTrans (matrix_lookup _ _ _ _ _ hk hi).eqSymm)
  have b := (matrix_lookup (transpose C' m' m') m' m' _ _ hj hk).eqTrans
    ((embed_congr (transpose_lookup _ _ _ _ _ hj hk)).eqTrans (matrix_lookup _ _ _ _ _ hk hj).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr b.eqSymm a).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem left_eq (p C m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (cost C m)) :
    Γ ⊢[PRAAx] same (mul (lift (left C m) m) (lift C m) m) (scaleMatrix (cost C m) m) m m := by
  have h := adj_eq p (transpose C m m) m hp hn
  unfold same sameRow
  ipra_enter [hi,hj] with [h] using [subst_left,subst_cost,subst_lift,subst_mul,subst_scaleMatrix,
    subst_same,subst_determinant,subst_transpose,subst_adj]
  ipra_scope [i,j] sh Δ shifting [C,m]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((exchange (adj (transpose C' m' m') m') C' m' i j hi hj).eqTrans
      ((right_map_cell _ _ _ _ _ _ _ hj hi).eqSymm.eqTrans ((get h hj hi).eqTrans ?_)))
  exact (TerminalIndexedScale.entry _ _ _ _ hj hi).eqTrans
    ((qmul_congr (delta_symm _ _) (.eqRefl _)).eqTrans (TerminalIndexedScale.entry _ _ _ _ hi hj).eqSymm)

#print axioms integral_left
#print axioms left_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
