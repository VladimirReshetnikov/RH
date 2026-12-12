import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMatrixTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorSymmetry
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Core.BlockSum

/-! Enumerate the squared entries of the exact projector by columns.
Their sum is the trace of the projector squared, hence its rank. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalBlockSums (sum_blocks block_body_at)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadOrthogonalProjector (projector subst_projector symmetric idempotent)
open SpreadMatrixTrace (dimension diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entryAt (P M j : PTm n) := cell P (rem j M) (quo j M)

ipra_subst entryAt

def body : PTm 2 :=
  let u := entryAt (sndT (var 1)) (fstT (var 1)) (var 0)
  qmul u (point u)

theorem body_at (P M j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (pairT M P) ≐ qmul (entryAt P M j) (point (entryAt P M j)) := by
  ipra_eval [body,subst_entryAt,subst_qmul,subst_point]

theorem block_at (A M N k : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N)
    (hM : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] lt k M) :
    let P := projector A M N
    Γ ⊢[PRAAx] sum (offB body) M (pairT (M*k) (pairT M P)) ≐ cell P k k := by
  intro P
  refine Prf.eqTrans ?_ ((right_map_cell P P M M M k k hk hk).eqSymm.eqTrans
    (idempotent A M N k k hA ha hk hk))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hA,ha,hM,hk] using [P,subst_projector,subst_scalarData,subst_shape,subst_rank]
  have pos := BlockSum.qr_block (i := Syn.shift k) (Common.pos_of_one_le hM) hi
  refine (offset_at body _ _ _).eqTrans ((body_at _ _ _).eqTrans ?_)
  unfold entryAt
  ipra_rw [mul_comm (Syn.shift M) (Syn.shift k),pos.andE₁,pos.andE₂] using [subst_cell,subst_point,subst_qmul]
  exact (qmul_congr (.eqRefl _) (symmetric _ _ _ _ _ hA ha hi hk)).eqTrans
    ((qmul_commutative _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem squares (A M N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] sum body (M*M) (pairT M (projector A M N)) ≐ naturalPoint N := by
  refine (sum_blocks body M M _).eqTrans (Prf.eqTrans ?_ (dimension A M N hA ha))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hA,ha,hM] using [subst_shape,subst_rank,subst_projector]
  rw [diagonal_at]
  exact (block_body_at body _ _ _).eqTrans (block_at _ _ _ _ hA ha hM hk)

#print axioms squares

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorTrace
