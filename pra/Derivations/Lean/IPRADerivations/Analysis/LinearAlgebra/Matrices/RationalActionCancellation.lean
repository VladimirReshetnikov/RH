import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZero
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Trace cancellation on an idempotent summand

If a subgroup average has zero trace on a commuting idempotent
summand then it annihilates the whole summand. This works for any
finite left action over the rationals and does not require a
character decomposition. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalDivision (rationalEq_of_eq rationalEq_refl reciprocal multiply_reciprocal_right
  multiply_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m E : PTm n}

namespace RationalIndependentColumns

theorem idempotent_of_trace_zero (h : Γ ⊢[PRAAx] idempotent E m)
    (tr : Γ ⊢[PRAAx] matTrace E m ≐ scalarZero) :
    Γ ⊢[PRAAx] matEq E (zeroMat m m) m m :=
  zero_of_selected_rank (W := E) (sym m) (pivots m)
    (RationalOrthogonalBasis.natCode_inj (m := zero) (rationalEq_of_eq
      ((idempotent_trace _ E m (sym m) (pivots m) h).eqSymm.eqTrans tr)))

end RationalIndependentColumns

namespace RationalProjectedEnergy

open RationalAlgebra (multiply_congr)
open RationalGreedySubspaceSelection (matAvg matSum)
open RationalIndependentColumns (idempotent product_idempotent idempotent_of_trace_zero)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq scaleMat_scaleMat
  scaleMat_one scaleMat_eq_mul_left)
open RationalMatrixAverages (test test_avg)
open RationalNaturalScaling (nat_nonzero)

variable {U p q : PTm 2} {N x y : PTm n}

theorem zero_average_on_image (hn : Γ ⊢[PRAAx] le one N)
    (act : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (op : Γ ⊢[PRAAx] preserves U E N m x)
    (idem : Γ ⊢[PRAAx] idempotent E m)
    (tr : Γ ⊢[PRAAx] test E (matSum U N x m) m ≐ scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul E (matAvg U N x m) m m m) (zeroMat m m) m m :=
  idempotent_of_trace_zero (product_idempotent idem (average_idempotent hn act) (commute_average op))
    ((test_avg U E N x m).eqTrans ((multiply_congr (.eqRefl _) tr).eqTrans (multiply_zero_right _)))

theorem zero_sum_on_image (hn : Γ ⊢[PRAAx] le one N)
    (act : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (op : Γ ⊢[PRAAx] preserves U E N m x)
    (idem : Γ ⊢[PRAAx] idempotent E m)
    (tr : Γ ⊢[PRAAx] test E (matSum U N x m) m ≐ scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul E (matSum U N x m) m m m) (zeroMat m m) m m := by
  let t := natCode N
  let A := matMul E (matSum U N x m) m m m
  have e := matEq_trans (matEq_symm (scaleMat_mul_left (reciprocal t) E _ m m m))
    (zero_average_on_image hn act op idem tr)
  have cancel := matEq_trans (scaleMat_scaleMat (Γ := Γ) t (reciprocal t) A m m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq
      (multiply_reciprocal_right t (nat_nonzero N hn))) (matEq_refl A m m)) (scaleMat_one A m m))
  refine matEq_trans (matEq_symm cancel) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl t) e)
    (matEq_trans (scaleMat_eq_mul_left t _ _ _) (matMul_zero_right _ _ _ _))

#print axioms idempotent_of_trace_zero
#print axioms zero_average_on_image
#print axioms zero_sum_on_image

end RationalProjectedEnergy

end LeanProofs.IPRA.Analysis
