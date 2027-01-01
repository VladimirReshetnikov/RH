import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianKroneckerCopies
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankKernelComparison

/-! # A nonzero block gives a lower bound on Kronecker rank

Restrict to the columns of the block, then compare right kernels on
its rows. Cancelling the recoded scalar works even when
neither input matrix has canonical cells. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta table table_lookup table_scalar_shape)
open GaussianRationalFiniteRoots (product_zero_reflect)
open GaussianRationalHorner (qzero qmul subst_qzero)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData sum_scale_of)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankKernelComparison (rank_le_rank_of_null_inclusion)
open GaussianRationalRankNullityCriterion (rank reader reader_at reader_delta_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape right_map_cell rank_right_map_le)
open GaussianRationalRowElimination (shape rowDot null_at subst_nullRows dot_body_at subst_dotData row_dot_canonical)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianTranslatedNonconstant (recode subst_recode recode_canonical)
open SpreadNeighborRepeatedColumns (offset_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B a b c k h j i t : PTm n}

private def pick (k c j : PTm n) := table (delta (var 2 + var 1) (var 0)) (k*c) k (k*j)

ipra_subst pick

private theorem pick_at (j : PTm n) (hi : Γ ⊢[PRAAx] lt i (k*c))
    (ht : Γ ⊢[PRAAx] lt t k) :
    Γ ⊢[PRAAx] cell (pick k c j) i t ≐ delta (k*j+t) i := by
  refine (table_lookup _ _ _ _ _ _ hi ht).eqTrans ?_
  ipra_eval [inst3,subst_delta]

private theorem block_at (X : PTm n) {m : PTm n}
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j c) (ht : Γ ⊢[PRAAx] lt t k) :
    Γ ⊢[PRAAx] cell (rightMap X (pick k c j) m (k*c) k) i t ≐ recode (cell X i (k*j+t)) := by
  have d := GaussianRationalMatrixFiniteSums.sum_delta reader (k*c) (k*j+t) (entry X i) (offset_lt ht hj)
  rw [reader_at] at d
  refine (right_map_cell _ _ _ _ _ _ _ hi ht).eqTrans (Prf.eqTrans ?_ d)
  refine GaussianRationalFiniteSum.sum_congr_bounded _
    (GaussianRationalMatrixFiniteSums.deltaBody reader) _ _ (pairT (k*j+t) (entry X i)) ?_
  ipra_enter [hl] with [ht] using [subst_scalarData,subst_pick,subst_entry]
  exact ipra_chain [scalar_body_at _ _ _ _ _, qmul_commutative _ _,
    qmul_congr (pick_at _ hl ht) (.eqRefl _), ← reader_delta_body_at _ _ _]

private theorem block_dot (A B x : PTm n)
    (hh : Γ ⊢[PRAAx] lt h a) (hj : Γ ⊢[PRAAx] lt j c) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] rowDot (rightMap (kron A B a b c k) (pick k c j) (b*a) (k*c) k) k x (b*h+i) ≐
      qmul (cell A h j) (rowDot B k x i) := by
  unfold rowDot
  apply sum_scale_of
  ipra_enter [ht] with [hh,hj,hi] using [subst_dotData,subst_cell,subst_rightMap,subst_kron,subst_pick]
  exact ipra_chain [dot_body_at _ _ _ _, qmul_congr (block_at _ (offset_lt hi hh) hj ht) (.eqRefl _),
    qmul_recode_left _ _, qmul_congr (read_blocks _ _ hh hi hj ht) (.eqRefl _),
    qmul_associative _ _ _, qmul_congr (.eqRefl _) (dot_body_at _ _ _ _).eqSymm]

theorem rank_le_kron (hh : Γ ⊢[PRAAx] lt h a) (hj : Γ ⊢[PRAAx] lt j c)
    (nz : Γ ⊢[PRAAx] neg (recode (cell A h j) ≐ qzero)) (s : Γ ⊢[PRAAx] shape B b k) :
    Γ ⊢[PRAAx] le (rank B b k) (rank (kron A B a b c k) (b*a) (k*c)) := by
  refine le_trans ?_ (rank_right_map_le (kron A B a b c k) (pick k c j) (b*a) (k*c) k
    (table_scalar_shape _ _ _ _))
  refine rank_le_rank_of_null_inclusion _ _ _ _ _ s (right_map_shape _ _ _ _ _) ?_
  ipra_enter [null,hi] with [hh,hj,nz] using [subst_nullRows,subst_rightMap,subst_kron,subst_pick,
    subst_recode,subst_cell,subst_qzero]
  refine product_zero_reflect _ _ (recode_canonical _) (row_dot_canonical _ _ _ _) nz ?_
  exact ipra_chain [qmul_recode_left _ _, ← block_dot _ _ _ hh hj hi,
    null_at _ _ _ _ _ null (offset_lt hi hh)]

theorem kron_rank (hh : Γ ⊢[PRAAx] lt h a) (hj : Γ ⊢[PRAAx] lt j c)
    (nz : Γ ⊢[PRAAx] neg (recode (cell A h j) ≐ qzero)) (s : Γ ⊢[PRAAx] shape B b k)
    (full : Γ ⊢[PRAAx] rank B b k ≐ k) :
    Γ ⊢[PRAAx] le k (rank (kron A B a b c k) (b*a) (k*c)) :=
  le_congr full (.eqRefl _) (rank_le_kron hh hj nz s)

#print axioms rank_le_kron
#print axioms kron_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
