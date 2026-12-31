import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerTraceResidue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Local divisibility of the squared norm in an isometric frame

The frame itself need not be integral. If Xg = gAW and A†A = cI, only W
and its adjoint have to be locally integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open RationalDivision (divide divide_congr divide_multiply_right divide_self rationalEq_refl)
open RationalIndependentColumns (induced_left_inverse right_of_equal_width)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic matTrace_scale)
open RationalMatrixValuation (trace_integral)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X g A W c m p : PTm n}

theorem hsNormSq_unitary_right (X : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (iso : Γ ⊢[PRAAx] isMetricIsometry G g m) :
    Γ ⊢[PRAAx] hsNormSq G G (matMul X g m m m) m m ≐ hsNormSq G G X m m := by
  let B := rectMetricAdjoint G G g m m
  let D := rectMetricAdjoint G G X m m
  have inv := right_of_equal_width (.eqRefl _) (induced_left_inverse G G g m m nz iso)
  have rev := rectMetricAdjoint_mul G G G X g m m m nz
  refine (matTrace_congr_matEq (matEq_matMul rev (matEq_refl _ _ _))).eqTrans ?_
  refine (matTrace_congr_matEq (matEq_symm (matMul_assoc (matMul B D m m m) X g m m m m))).eqTrans ?_
  refine (matTrace_mul_cyclic (matMul (matMul B D m m m) X m m m) g m m).eqTrans ?_
  apply matTrace_congr_matEq
  have cancel := matEq_trans (matEq_symm (matMul_assoc g B D m m m m))
    (matEq_trans (matMul_congr_left D m m m inv) (matMul_id_left D m m))
  exact matEq_trans (matEq_symm (matMul_assoc g (matMul B D m m m) X m m m m))
    (matMul_congr_left X m m m cancel)

theorem hsNormSq_similitude_left (W : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (pair : Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G G A m m) A m m m)
      (scaleMat c (identityMat m) m m) m m) :
    Γ ⊢[PRAAx] hsNormSq G G (matMul A W m m m) m m ≐ multiply c (hsNormSq G G W m m) := by
  let D := rectMetricAdjoint G G W m m
  have rev := rectMetricAdjoint_mul G G G A W m m m nz
  refine (matTrace_congr_matEq ?_).eqTrans (matTrace_scale c (matMul D W m m m) m)
  refine matEq_trans ?_ (scaleMat_mul_left c D W m m m)
  have act := matEq_trans (matMul_congr_left W m m m pair)
    (matEq_trans (scaleMat_mul_right c _ W m m m)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left W m m)))
  let B := rectMetricAdjoint G G A m m
  refine matEq_trans (matMul_congr_left (matMul A W m m m) m m m rev) ?_
  refine matEq_trans (matMul_assoc D B (matMul A W m m m) m m m m) ?_
  exact matMul_congr_right D m m m (matEq_trans
    (matEq_symm (matMul_assoc B A W m m m m)) act)

theorem integral_norm_of_frame_factor
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (iso : Γ ⊢[PRAAx] isMetricIsometry G g m)
    (rep : Γ ⊢[PRAAx] matEq (matMul X g m m m) (matMul g (matMul A W m m m) m m m) m m)
    (pair : Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G G A m m) A m m m)
      (scaleMat c (identityMat m) m m) m m)
    (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (idw : Γ ⊢[PRAAx] integralRect p (rectMetricAdjoint G G W m m) m m) :
    Γ ⊢[PRAAx] integral p (divide (hsNormSq G G X m m) c) := by
  let t := hsNormSq G G W m m
  have fact := (hsNormSq_unitary_right X nz iso).eqSymm.eqTrans
    ((hsNormSq_congr_matEq rep).eqTrans ((hsNormSq_unitary_left G G g _ m m iso).eqTrans
      ((hsNormSq_similitude_left W nz pair).eqTrans (multiply_commutative c t))))
  have eq := (divide_congr fact (.eqRefl c)).eqTrans ((divide_multiply_right t c c).eqTrans
    (multiply_congr (.eqRefl t) (divide_self c hc)))
  have it : Γ ⊢[PRAAx] integral p t :=
    trace_integral hp (integralRect_matMul _ _ _ _ _ _ hp idw iw)
  exact integral_congr (.eqRefl _) eq.eqSymm (integral_multiply _ _ _ hp it (integral_one p hp))

#print axioms hsNormSq_unitary_right
#print axioms hsNormSq_similitude_left
#print axioms integral_norm_of_frame_factor

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
