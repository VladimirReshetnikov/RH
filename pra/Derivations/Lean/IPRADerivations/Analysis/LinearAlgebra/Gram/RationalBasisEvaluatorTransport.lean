import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorUnit

/-! # The extended map commutes with scalar multiplication

On a tensor column the scalar acts on the final factor. Associativity
of the regular representation moves this action to the evaluated column. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalKroneckerProduct (matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric regRep stdCol
  isRatAlg subst_isRatAlg inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h W : PTm n}

private theorem on_vector (V v N z : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) :
    let L := linear E V v N h
    let p := v*h
    let q := N*h
    Γ ⊢[PRAAx] matEq
      (matMul (matMul L (blockMetric W N h) p q q) (inject N h z) p q N)
      (matMul (matMul (blockMetric W v h) L p p q) (inject N h z) p q N) p N := by
  intro L p q
  let S := blockMetric W v h
  let T := blockMetric (regRep E h z) v h
  have scalar := matEq_trans (matKron_congr_matEq (matEq_refl (identityMat v) v v)
    (regular_vector z alg hw)) (matEq_symm (scalar_product W (regRep E h z) v h))
  refine matEq_trans (matMul_assoc L _ _ p q q N)
    (matEq_trans (matMul_congr_right L p q N (scalar_vector W N h z)) ?_)
  refine matEq_trans (evaluate E V v N h _) (matEq_trans (matMul_congr_left V p p N scalar) ?_)
  exact matEq_trans (matMul_assoc S T V p p p N)
    (matEq_symm (matEq_trans (matMul_assoc S L _ p p q N)
      (matMul_congr_right S p p N (evaluate E V v N h z))))

theorem linear_scalar (V v N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) :
    Γ ⊢[PRAAx] matEq (matMul (linear E V v N h) (blockMetric W N h) (v*h) (N*h) (N*h))
      (matMul (blockMetric W v h) (linear E V v N h) (v*h) (v*h) (N*h)) (v*h) (N*h) := by
  apply of_picks
  unfold onPicks
  ipra_enter [_hj] with [alg,hw] using [subst_isRatAlg,subst_inRegAlg,subst_matEq,
    subst_matMul,subst_blockMetric,subst_linear,subst_pick]
  exact on_vector _ _ _ (stdCol _ (var 0)) alg hw

#print axioms linear_scalar

end LeanProofs.IPRA.Analysis.RationalSplitColumn
