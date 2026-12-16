import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorVector

/-! # Tensor columns under a regular scalar -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq matKron_id)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric regRep subst_regRep regRep_algMul
  isRatAlg subst_isRatAlg inRegAlg subst_inRegAlg algCoords regRep_congr_matEq stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a W D A B V X Y v N h j m r z : PTm n}

theorem scalar_vector (W N h z : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockMetric W N h) (inject N h z) (N*h) (N*h) N)
      (inject N h (matMul W z h h one)) (N*h) N := by
  let I := identityMat N
  have e := matEq_trans (matMul_matKron (Γ := Γ) I W I z N N N h h one)
    (matKron_congr_matEq (matMul_id_left I N N) (matEq_refl _ h one))
  have d : Γ ⊢[PRAAx] N*one ≐ N := by ipra_ring
  ipra_rw [d] at e using [subst_matEq,subst_matMul]
  exact e

theorem scalar_product (A B N h : PTm n) :
    let p := N*h
    Γ ⊢[PRAAx] matEq (matMul (blockMetric A N h) (blockMetric B N h) p p p)
      (blockMetric (matMul A B h h h) N h) p p :=
  matEq_trans (matMul_matKron _ A _ B N N N h h h)
    (matKron_congr_matEq (matMul_id_left _ N N) (matEq_refl _ h h))

theorem regular_vector (z : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) :
    Γ ⊢[PRAAx] matEq (regRep E h (matMul W z h h one))
      (matMul W (regRep E h z) h h h) h h := by
  unfold inRegAlg at hw
  exact matEq_trans (regRep_congr_matEq (matMul_congr_left z h h one hw))
    (matEq_trans (regRep_algMul E a h (algCoords W a h) z alg)
      (matMul_congr_left _ h h h (matEq_symm hw)))

def linear (E V v N h : PTm n) := extend (evaluator E v h) V (v*h) (v*h) N h

ipra_subst linear [subst_extend,subst_evaluator]

theorem extend_vector (L V u b N h z : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extend L V u b N h) (inject N h z) u (N*h) N)
      (matMul (matMul L (inject b h z) u (b*h) b) V u b N) u N :=
  matEq_trans (matMul_assoc L _ _ u (b*h) (N*h) N)
    (matEq_trans (matMul_congr_right L u (b*h) N (tensor_product V b N h z))
      (matEq_symm (matMul_assoc L _ V u (b*h) b N)))

theorem extend_unit {L b : PTm n} (V N : PTm n)
    (unit : Γ ⊢[PRAAx] matEq (matMul L (inject b h a) b (b*h) b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (extend L V b b N h) (inject N h a) b (N*h) N) V b N :=
  matEq_trans (extend_vector L V b b N h a)
    (matEq_trans (matMul_congr_left V _ _ N unit) (matMul_id_left V _ N))

theorem vector_product (E V v N h z : PTm n) :
    let b := v*h
    Γ ⊢[PRAAx] matEq (matMul (linear E V v N h) (inject N h z) b (N*h) N)
      (matMul (matMul (evaluator E v h) (inject b h z) b (b*h) b) V b b N) b N :=
  extend_vector (evaluator E v h) V (v*h) (v*h) N h z

#print axioms extend_vector
#print axioms extend_unit
#print axioms regular_vector
#print axioms vector_product

end LeanProofs.IPRA.Analysis.RationalSplitColumn
