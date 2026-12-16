import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Hilbert–Schmidt norm of a scaled isometry

For an isometry the adjoint times the map is the identity. Taking
the trace leaves only the dimension and the square of the scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalEq rationalLE rationalLE_congr reflexive)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul_assoc matMul_congr_left matMul_congr_right matEq_trans)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_id)
open RationalNonnegativeFiniteSums (product_nonnegative)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left rationalLE_mul_nonneg sq_nonneg)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open private natCode_nonneg_rat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {H U m c D R : PTm n}

theorem hsNormSq_unitary
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry H U m) :
    Γ ⊢[PRAAx] hsNormSq H H U m m ≐ natCode m := by
  let V := ratInv H m
  have adj := matMul_assoc (Γ := Γ) V (transpose U m m) H m m m m
  have gram := matEq_trans (matMul_congr_left U m m m adj)
    (matEq_trans (matMul_assoc V _ U m m m m) (matMul_congr_right V m m m iso))
  have inv := ratInv_mul_left H m (symmetric_positive_nonzero H m sh ph)
  exact (matTrace_congr_matEq (matEq_trans gram inv)).eqTrans (matTrace_id m)

theorem hsNormSq_scaled_unitary_eq (c : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry H U m) :
    Γ ⊢[PRAAx] hsNormSq H H (scaleMat c U m m) m m ≐ multiply (multiply c c) (natCode m) := by
  have inner := (hsInner_scale_right (Γ := Γ) H H c U U m m).eqTrans
    (multiply_congr (.eqRefl _) (hsNormSq_unitary sh ph iso))
  exact (hsInner_scale_left H H c U _ m m).eqTrans
    ((multiply_congr (.eqRefl _) inner).eqTrans (multiply_associative _ _ _).eqSymm)

theorem hsNormSq_scaled_unitary (c : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry H U m) :
    Γ ⊢[PRAAx] rationalEq (hsNormSq H H (scaleMat c U m m) m m)
      (multiply (multiply c c) (natCode m)) :=
  rationalEq_of_eq (hsNormSq_scaled_unitary_eq c sh ph iso)

theorem hsNormSq_scaled_unitary_le
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry H U m)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (multiply c c)) (natCode R)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq H H (scaleMat c U m m) m m))
      (natCode (R*m)) := by
  have nn := product_nonnegative _ _ (natCode_nonneg_rat (Γ := Γ) D) (sq_nonneg c)
  exact rationalLE_congr ((multiply_associative _ _ _).eqTrans
      (multiply_congr (.eqRefl _) (hsNormSq_scaled_unitary_eq c sh ph iso).eqSymm))
    (natCode_multiply R m) (rationalLE_mul_nonneg nn (natCode_nonneg_rat m) bound (reflexive _))

#print axioms hsNormSq_unitary
#print axioms hsNormSq_scaled_unitary_eq
#print axioms hsNormSq_scaled_unitary
#print axioms hsNormSq_scaled_unitary_le

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
