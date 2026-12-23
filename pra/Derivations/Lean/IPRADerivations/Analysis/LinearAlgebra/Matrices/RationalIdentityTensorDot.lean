import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerAssociation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm

/-! # Multiplying by a rational matrix tensored with an identity

The next block of a dot product at slot s reads only slot s of the
corresponding input block. The second table may have arbitrary entries. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalKroneckerProduct

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalHorner (qadd qmul qmul_canonical canonical_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_dot_congr scalarBody scalarData
  scalar_body_at subst_scalarData)
open GaussianRationalSingleTerm (othersZero sum_single)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open RationalGaussianEmbedding (embed embed_canonical embed_congr embed_multiply embed_zero embed_one)
open RationalMatrixAlgebra (identityMat subst_identityMat identityMat_diag identityMat_off)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b t k s N u : PTm n}

private theorem block_term (A Y j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a b) (ht : Γ ⊢[PRAAx] lt t k)
    (hs : Γ ⊢[PRAAx] lt s N) (hu : Γ ⊢[PRAAx] lt u N) :
    let X := matrix (matKron A (identityMat N) b k N N) (b*N) (k*N)
    Γ ⊢[PRAAx] inst2 (offB scalarBody) u (pairT (t*N) (scalarData X Y (a*N+s) j)) ≐
      qmul (qmul (embed (cell A a t)) (embed (cell (identityMat N) s u))) (cell Y (t*N+u) j) := by
  intro X
  refine (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr ?_ (.eqRefl _)))
  exact (matrix_lookup _ _ _ _ _ (Order.mul_add_lt_mul ha hs) (Order.mul_add_lt_mul ht hu)).eqTrans
    ((embed_congr (matKron_read_pair _ _ _ _ ha ht hs hu)).eqTrans (embed_multiply _ _))

theorem dot_id_right_step (A Y j : PTm n)
    (ha : Γ ⊢[PRAAx] lt a b) (ht : Γ ⊢[PRAAx] lt t k) (hs : Γ ⊢[PRAAx] lt s N) :
    let X := matrix (matKron A (identityMat N) b k N N) (b*N) (k*N)
    Γ ⊢[PRAAx] scalarDot X Y (succ t*N) (a*N+s) j ≐
      qadd (scalarDot X Y (t*N) (a*N+s) j) (qmul (embed (cell A a t)) (cell Y (t*N+s) j)) := by
  intro X
  let x := scalarData X Y (a*N+s) j
  have at_s := block_term A Y j ha ht hs hs
  refine (scalar_dot_congr (.eqRefl X) (.eqRefl Y) (succ_mul t N) (.eqRefl _) (.eqRefl _)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split scalarBody (t*N) N x).eqTrans (qadd_congr (.eqRefl _) ?_))
  refine (sum_single (offB scalarBody) N s (pairT (t*N) x) hs ?_
    (canonical_congr at_s (qmul_canonical _ _))).eqTrans (at_s.eqTrans (qmul_congr ?_ (.eqRefl _)))
  · unfold othersZero
    ipra_enter [hu,ne] with [ha,ht,hs] using
      [x,X,subst_scalarData,subst_matrix,subst_matKron,subst_identityMat,subst_inst2]
    refine (block_term _ _ _ ha ht hs hu).eqTrans ?_
    have off := (embed_congr (identityMat_off _ _ _ hs hu (Order.ne_symm ne))).eqTrans embed_zero
    exact (qmul_congr ((qmul_congr (.eqRefl _) off).eqTrans (qmul_zero_right _))
      (.eqRefl _)).eqTrans (qmul_zero_left _)
  · exact (qmul_congr (.eqRefl _)
      ((embed_congr (identityMat_diag _ _ _ hs hs (.eqRefl _))).eqTrans embed_one)).eqTrans
        (qmul_one_right _ (embed_canonical _))

#print axioms dot_id_right_step

end LeanProofs.IPRA.Analysis.RationalKroneckerProduct
