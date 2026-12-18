import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedSpans
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # The equality case of the trace and rank bound

The pairing with a scaled column projector is its scale times the trace.
If that value dominates the energy of the matrix and the squared scale
times the rank, the matrix equals the scaled projector. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalIdempotentBasis

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative natCode_order)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalDivision (rationalEq_refl reciprocal)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selected_projector)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic
  metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (hsInner hsNormSq matEq_of_hs_bounds hsInner_scale_left
  hsInner_scale_right)
open RationalNaturalScaling (divide_scale)
open RationalRealification (adjoint_id_metric)
open RationalSymmetricFactorization (symmetric_positive_nonzero)
open RationalTensorPower (span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m s u : PTm n}

theorem scale_span_of_trace
    (energy : Γ ⊢[PRAAx] rationalLE (matTrace (matMul A (transpose A m m) m m m) m)
      (multiply s (matTrace A m)))
    (size : Γ ⊢[PRAAx] rationalLE (multiply s (multiply s (natCode (rank A m))))
      (multiply s (matTrace A m))) :
    Γ ⊢[PRAAx] matEq A (scaleMat s (span A m m) m m) m m := by
  let I := identityMat m
  let P := span A m m
  let B (X Y : PTm n) := hsInner I I X Y m m
  have data := selected_projector (Γ := Γ) I A m m (sym m) (pivots m)
  have nz := symmetric_positive_nonzero I m (sym (Γ := Γ) m) (pivots m)
  have adj := metricAdjoint_eq_of_self_adjoint I P m nz data.andE₁.andE₂
  have cross : Γ ⊢[PRAAx] B (scaleMat s P m m) A ≐ multiply s (matTrace A m) :=
    (hsInner_scale_left _ _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _)
      (matTrace_congr_matEq (matEq_trans (matMul_congr_left A m m m adj) data.andE₂.andE₂)))
  have tr : Γ ⊢[PRAAx] B P P ≐ natCode (rank A m) :=
    (matTrace_congr_matEq (matEq_trans (matMul_congr_left P m m m adj)
      data.andE₁.andE₁)).eqTrans data.andE₂.andE₁
  have norm := (matTrace_congr_matEq (matMul_congr_left A m m m
    (adjoint_id_metric (Γ := Γ) A m m))).eqTrans (matTrace_mul_cyclic _ _ m m)
  have scaled : Γ ⊢[PRAAx] hsNormSq I I (scaleMat s P m m) m m ≐
      multiply s (multiply s (natCode (rank A m))) :=
    (hsInner_scale_left _ _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _)
      ((hsInner_scale_right _ _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _) tr)))
  exact matEq_of_hs_bounds (rationalLE_congr norm.eqSymm cross.eqSymm energy)
    (rationalLE_congr scaled.eqSymm cross.eqSymm size)

theorem span_of_rank_bound (hm : Γ ⊢[PRAAx] le one m)
    (tr : Γ ⊢[PRAAx] matTrace A m ≐ natCode (m*u))
    (energy : Γ ⊢[PRAAx] rationalLE (matTrace (matMul A (transpose A m m) m m m) m)
      (natCode (m*(m*u))))
    (r : Γ ⊢[PRAAx] le (rank A m) u) :
    Γ ⊢[PRAAx] matEq (scaleMat (reciprocal (natCode m)) A m m) (span A m m) m m := by
  let t := natCode m
  have e := (multiply_congr (.eqRefl t) tr).eqTrans (natCode_multiply m (m*u))
  have h := multiply_monotone t _ _ (natCode_nonnegative _) (natCode_order _ _ r)
  have h' := rationalLE_congr (.eqRefl _) ((natCode_multiply _ _).eqTrans tr.eqSymm) h
  have scaled := scale_span_of_trace (rationalLE_congr (.eqRefl _) e.eqSymm energy)
    (multiply_monotone _ _ _ (natCode_nonnegative _) h')
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) scaled) (divide_scale _ _ _ _ hm)

#print axioms scale_span_of_trace
#print axioms span_of_rank_bound

end LeanProofs.IPRA.Analysis.RationalIdempotentBasis
