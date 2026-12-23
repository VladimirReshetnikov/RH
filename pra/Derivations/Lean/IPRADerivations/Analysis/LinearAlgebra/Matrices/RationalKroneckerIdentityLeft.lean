import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm

/-! # Reading one copy of a repeated rational matrix

Stack the inputs by blocks of N rows. A row of I ⊗ F reads only its
own input block. The same tensor construction repeats a left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixAlgebra
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianKroneckerProduct (isKron_read)
open GaussianRationalHorner (qmul canonical_congr qmul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData
  scalar_body_at scalar_dot_canonical zeroTerms sum_zero_of_terms)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalSingleTerm (othersZero sum_single)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalKroneckerProduct

private theorem block_term (F Y j : PTm n) {p c r b a t N : PTm n}
    (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] lt r b)
    (ha : Γ ⊢[PRAAx] lt a c) (ht : Γ ⊢[PRAAx] lt t N) :
    let K := matrix (matKron (identityMat c) F c c b N) (b*c) (N*c)
    Γ ⊢[PRAAx] inst2 (offB scalarBody) t (pairT (N*a) (scalarData K Y (b*p+r) j)) ≐
      qmul (delta p a) (qmul (cell (matrix F b N) r t) (cell Y (N*a+t) j)) := by
  intro K
  have h : Γ ⊢[PRAAx] GaussianKroneckerProduct.isKron K
      (matrix (identityMat c) c c) (matrix F b N) c c b N := by
    dsimp only [K]
    ipra_rw [mul_comm b c, mul_comm N c] using [GaussianKroneckerProduct.subst_isKron,subst_matrix]
    exact matrix_matKron _ _ _ _ _ _
  have d := (matrix_lookup (identityMat c) c c p a hp ha).eqTrans (embed_identity_entry hp ha)
  exact ipra_chain [inst2_offB_pair scalarBody t (N*a) _, scalar_body_at K Y (b*p+r) j _,
    qmul_congr (isKron_read h hp hr ha ht) (.eqRefl _), qmul_associative _ _ _,
    qmul_congr d (.eqRefl _)]

/-- One block of the indicated column suffices, even for a zero-width input. -/
theorem scalar_dot_id_left (F Y Z j : PTm n) {p c r b N : PTm n}
    (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] lt r b)
    (at_block : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift Y) (Syn.shift N * Syn.shift p + var 0) (Syn.shift j) ≐
      cell (Syn.shift Z) (var 0) (Syn.shift j))) :
    Γ ⊢[PRAAx] scalarDot (matrix (matKron (identityMat c) F c c b N) (b*c) (N*c))
      Y (N*c) (b*p+r) j ≐ scalarDot (matrix F b N) Z N r j := by
  let K := matrix (matKron (identityMat c) F c c b N) (b*c) (N*c)
  let x := scalarData K Y (b*p+r) j
  have hit : Γ ⊢[PRAAx] inst2 (blockBody scalarBody) p (pairT N x) ≐
      scalarDot (matrix F b N) Z N r j := by
    refine (block_body_at scalarBody N p x).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
    ipra_enter [ht] with [hp,hr] using [x,K,subst_scalarData,subst_matrix,subst_matKron,subst_identityMat]
    exact ipra_chain [block_term _ _ _ hp hr hp ht,
      qmul_congr (delta_equal _ _ (.eqRefl _)) (qmul_congr (.eqRefl _) (at_block.allOpen.wk.impE ht)),
      qmul_commutative _ _, qmul_one_right _ (qmul_canonical _ _), ← scalar_body_at _ _ _ _ _]
  refine ipra_chain [sum_blocks scalarBody N c x, sum_single (blockBody scalarBody) c p (pairT N x)
    hp ?_ (canonical_congr hit (scalar_dot_canonical _ _ _ _ _)), hit]
  unfold othersZero
  ipra_enter [ha,ne] with [hp,hr] using [x,K,subst_scalarData,subst_matrix,subst_matKron,subst_identityMat]
  refine (block_body_at scalarBody _ _ _).eqTrans (sum_zero_of_terms _ _ _ ?_)
  unfold zeroTerms
  ipra_enter [ht] with [hp,hr,ha,ne] using [subst_scalarData,subst_matrix,subst_matKron,subst_identityMat]
  exact ipra_chain [block_term _ _ _ hp hr ha ht,
    qmul_congr (delta_unequal _ _ (Order.ne_symm ne)) (.eqRefl _), qmul_zero_left _]

#print axioms scalar_dot_id_left

end RationalKroneckerProduct

namespace RationalFullRankSolver

open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq matKron_id)

theorem full_columns_id_left (c : PTm n) {V b s : PTm n} (h : Γ ⊢[PRAAx] fullColumns V b s) :
    Γ ⊢[PRAAx] fullColumns (matKron (identityMat c) V c c b s) (b*c) (s*c) := by
  ipra_rw [mul_comm b c, mul_comm s c] using [subst_fullColumns]
  have pair := matMul_matKron (Γ := Γ) (identityMat c) (leftInverse V b s)
    (identityMat c) V c c c s b s
  have both := matKron_congr_matEq (matMul_id_left (identityMat c) c c) (left_inverse V b s h)
  exact full_of_left_inverse (matEq_trans pair (matEq_trans both (matKron_id c s)))

#print axioms full_columns_id_left

end RationalFullRankSolver

end LeanProofs.IPRA.Analysis
