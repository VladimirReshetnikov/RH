import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTranspose
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Isometries of the rational filling action

Transposing each input transposes the matrix of products of minors.
Consequently the composition law on fillings takes orthogonal matrices
to an orthogonal matrix, with equality tested on rational values. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open GaussianFillingAction (transposedInputs operator_transpose identities composition
  subst_composition composition_at composeAt operator_inverse)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightInverseRank (subst_identityCells)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual subst_scalarCellsEqual scalarRowEqual)
open RationalArgmin (subst_rationalEq)
open RationalFullRankSolver (embedded_identity full_of_left_inverse subst_fullColumns)
open RationalGaussianEmbedding (embed_congr rational_equal_of_embed)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open TerminalFillingProductAction (subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def transposeBody : PTm 2 :=
  let b := size (fstT (var 1)) (var 0)
  transpose (entry (sndT (var 1)) (var 0)) b b

def transposes (D A d : PTm n) := sequence transposeBody d (pairT D A)

ipra_subst transposes

theorem transposes_at (D A : PTm n) {d k : PTm n} (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (transposes D A d) k ≐ transpose (entry A k) (size D k) (size D k) := by
  refine (sequence_decode transposeBody (x := pairT D A) hk).eqTrans ?_
  ipra_eval [transposeBody,subst_transpose,subst_size,subst_entry]

theorem matrix_transpose (A b : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrix (transpose A b b) b b) (transpose (matrix A b b) b b) b := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] using [subst_valueEqual,subst_cell,subst_matrix,subst_transpose]
  apply value_equal_of_code
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans
      ((matrix_lookup _ _ _ _ _ hj hi).eqSymm.eqTrans (transpose_lookup _ _ _ _ _ hi hj).eqSymm))

theorem lift_transposes (D A d : PTm n) :
    Γ ⊢[PRAAx] transposedInputs D (lift D A d) (lift D (transposes D A d) d) d := by
  unfold transposedInputs
  ipra_enter [hk] using [subst_scalarCellsEqual,subst_transpose,subst_dimension,
    subst_entry,subst_lift,subst_transposes]
  ipra_scope k sh Δ shifting [D,A,d]
  ipra_rw [lift_at D' (transposes D' A' d') (d := d') hk, lift_at D' A' (d := d') hk,
    transposes_at D' A' (d := d') hk]
  exact matrix_transpose _ _

theorem action_transpose (D A d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] matEq (transpose (action D A d) b b) (action D (transposes D A d) d) b b := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hd] using [subst_fillingValid,subst_rationalEq,subst_cell,subst_transpose,
    subst_action,subst_transposes,subst_retainedFillingCount]
  ipra_scope [i,j] sh Δ shifting [D,A,d]
  have original := RationalGaussianProduct.at_cell (action_embeds D' A' d' hd) hj hi
  have flipped := RationalGaussianProduct.at_cell (action_embeds D' (transposes D' A' d') d' hd) hi hj
  have e := operator_transpose hd (lift_transposes D' A' d') hi hj
  exact rational_equal_of_embed _ _ ((embed_congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans
    (original.eqTrans (flipped.eqTrans e).eqSymm))

def orthogonalInputs (D A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    let b := size (Syn.shift D) (var 0)
    let X := entry (Syn.shift A) (var 0)
    matEq (matMul (transpose X b b) X b b b) (identityMat b) b b)

ipra_subst orthogonalInputs [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,
  subst_transpose,subst_identityMat,subst_entry,subst_size]

theorem orthogonal_at {D A d k : PTm n} (h : Γ ⊢[PRAAx] orthogonalInputs D A d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    let b := size D k
    let X := entry A k
    Γ ⊢[PRAAx] matEq (matMul (transpose X b b) X b b b) (identityMat b) b b := by
  ipra_elim h at k with [hk] using [orthogonalInputs,subst_matEq,subst_matMul,subst_transpose,
    subst_identityMat,subst_entry,subst_size]

theorem independent_of_orthogonal {D A d : PTm n} (h : Γ ⊢[PRAAx] orthogonalInputs D A d) :
    Γ ⊢[PRAAx] independent D A d := by
  unfold independent
  ipra_enter [hk] with [h] using [subst_orthogonalInputs,subst_fullColumns,subst_entry,subst_size]
  exact full_of_left_inverse (orthogonal_at h hk)

theorem orthogonal_columns (D A d : PTm n) (h : Γ ⊢[PRAAx] orthogonalInputs D A d) :
    Γ ⊢[PRAAx] identities D (composition D (lift D (transposes D A d) d) (lift D A d) d) d := by
  unfold identities
  ipra_enter [hk] with [h] using [subst_orthogonalInputs,subst_entry,subst_dimension,
    subst_identityCells,subst_composition,subst_lift,subst_transposes]
  ipra_scope k sh Δ shifting [D,A,d]
  ipra_rw [composition_at D' (lift D' (transposes D' A' d') d') (lift D' A' d') hk]
  dsimp only [composeAt]
  ipra_rw [lift_at D' (transposes D' A' d') (d := d') hk, lift_at D' A' (d := d') hk,
    transposes_at D' A' (d := d') hk]
  exact embedded_identity (orthogonal_at h hk)

theorem action_orthogonal (D A d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] orthogonalInputs D A d) :
    let b := retainedFillingCount D d
    let U := action D A d
    Γ ⊢[PRAAx] matEq (matMul (transpose U b b) U b b b) (identityMat b) b b := by
  intro b U
  refine matEq_trans (matMul_congr_left U b b b (action_transpose D A d hd)) ?_
  exact RationalGaussianProduct.right_inverse (action_embeds D (transposes D A d) d hd)
    (action_embeds D A d hd) (operator_inverse _ _ _ _ hd (orthogonal_columns D A d h))

theorem action_isometry (D A d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] orthogonalInputs D A d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] matEq (metricGram (identityMat b) (action D A d) b b) (identityMat b) b b :=
  matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _)) (action_orthogonal D A d hd h)

#print axioms action_transpose
#print axioms independent_of_orthogonal
#print axioms action_orthogonal
#print axioms action_isometry

end LeanProofs.IPRA.Analysis.RationalFillingAction
