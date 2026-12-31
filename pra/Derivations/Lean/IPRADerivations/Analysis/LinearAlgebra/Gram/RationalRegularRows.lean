import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastBlock
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPivotLeft

/-! # Regular blocks in full and final row congruences

The full displacement and its last block row are matrices over the
same rational algebra. Their scalar factors act on all summands and
on a single summand respectively.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_matKron isBlockAlgMat_matMul isBlockAlgMat_sub)
open RationalBlockRank (single_in_field)
open RationalMatrixAlgebra (identityMat matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMetricGraph (reader_block)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h U Z B D : PTm n}

theorem regular_rows (alg : Γ ⊢[PRAAx] isRatAlg E a h) (hu : Γ ⊢[PRAAx] le one U)
    (rz : Γ ⊢[PRAAx] isBlockAlgMat E a U U h Z) :
    let R := lastBlock U h
    let m := U*h
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h (matSub Z (identityMat m) m m) ⋏
      isBlockAlgMat E a one U h (matSub (matMul R Z h m m) R h m) := by
  have size := (Common.pos_of_one_le hu).eqTrans (succ_eq_add_one (pred U))
  have r := reader_block alg (Prf.eqRefl (pred U*h)) size
  have row := isBlockAlgMat_sub (isBlockAlgMat_matMul alg r rz) r
  ipra_rw [one_mul h] at row using [subst_isBlockAlgMat,subst_matSub,subst_matMul]
  exact .andI (isBlockAlgMat_sub rz (isBlockAlgMat_id E a U h alg)) row

theorem regular_factors (U : PTm n) (a₁ : Γ ⊢[PRAAx] inRegAlg E a h B)
    (a₂ : Γ ⊢[PRAAx] inRegAlg E a h D) :
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h (blockMetric B U h) ⋏ isBlockAlgMat E a one one h D :=
  .andI (isBlockAlgMat_matKron (identityMat U) B E a U U h a₁) (single_in_field a₂)

#print axioms regular_rows
#print axioms regular_factors

end LeanProofs.IPRA.Analysis.RationalNormRows
