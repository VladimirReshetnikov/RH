import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse

/-! # A change of generators preserves a metric projection

Both absorption identities follow from an inclusion of column spaces.
Only the larger space needs a nonsingular Gram matrix for absorption.
The argument works without a positivity hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalSectionAgreement

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalIndependentColumns (metricLeft metric_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector metricGram metricProjector_mul_V)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSplitColumn (dual)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V W X Y m k d : PTm n}

theorem absorb_target
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (inc : Γ ⊢[PRAAx] matEq (matMul V X m k d) W m d) :
    let P := metricProjector H V m k
    let Q := metricProjector H W m d
    Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m := by
  let P := metricProjector H V m k
  let L := metricLeft H W m d
  have fixed := matEq_trans (matMul_congr_right P m m d (matEq_symm inc))
    (matEq_trans (matEq_symm (matMul_assoc P V X m m k d))
      (matEq_trans (matMul_congr_left X m k d (metricProjector_mul_V _ _ _ _ nz)) inc))
  have e := metric_right (Γ := Γ) H W m d
  exact matEq_trans (matMul_congr_right P m m m (matEq_symm e))
    (matEq_trans (matEq_symm (matMul_assoc P W L m m d m))
      (matEq_trans (matMul_congr_left L m d m fixed) e))

theorem absorb_source
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (inc : Γ ⊢[PRAAx] matEq (matMul V X m k d) W m d) :
    let P := metricProjector H V m k
    let Q := metricProjector H W m d
    Γ ⊢[PRAAx] matEq (matMul Q P m m m) Q m m := by
  let P := metricProjector H V m k
  let T := transpose X k d
  have tr := matEq_trans (transpose_congr_matEq (matEq_symm inc)) (transpose_matMul V X m k d)
  have rows := matEq_trans (matMul_congr_left H d m m tr) (matMul_assoc _ _ _ _ _ _ _)
  have e := matEq_trans (matMul_congr_left P d m m rows)
    (matEq_trans (matMul_assoc T (dual H V m k) P d k m m)
      (matEq_trans (matMul_congr_right T d k m (dual_fixed nz)) (matEq_symm rows)))
  have fac := projection_factors (Γ := Γ) H W m d
  exact matEq_trans (matMul_congr_left P m m m fac)
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ m d m e) (matEq_symm fac)))

theorem same_projection
    (nv : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (nw : Γ ⊢[PRAAx] nonzero (determinant (metricGram H W m d) d))
    (vw : Γ ⊢[PRAAx] matEq (matMul V X m k d) W m d)
    (wv : Γ ⊢[PRAAx] matEq (matMul W Y m d k) V m k) :
    Γ ⊢[PRAAx] matEq (metricProjector H V m k) (metricProjector H W m d) m m :=
  matEq_trans (matEq_symm (absorb_source nw wv)) (absorb_target nv vw)

theorem change_generators
    (nv : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (nw : Γ ⊢[PRAAx] nonzero (determinant (metricGram H (matMul V X m k k) m k) k))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X k)) :
    Γ ⊢[PRAAx] matEq (metricProjector H V m k)
      (metricProjector H (matMul V X m k k) m k) m m :=
  same_projection nv nw (matEq_refl _ _ _) (matEq_trans (matMul_assoc V X (ratInv X k) m k k k)
    (matEq_trans (matMul_congr_right V m k k (ratInv_mul_right X k nx)) (matMul_id_right V m k)))

#print axioms same_projection
#print axioms change_generators

end LeanProofs.IPRA.Analysis.RationalSectionAgreement
