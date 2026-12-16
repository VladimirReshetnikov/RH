import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralShear

/-! # The central shear changes only the first block of a frame -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_zero_left matAdd_congr_matEq matAdd_zero_left)
open RationalLocalInversion (scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem centre_action (C M R A J p b t : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (centre C M p b) (stack R A J p b t) q q t)
      (stack (matSub R (scaleMat (natCode M) (matMul C J p p t) p t) p t) A J p b t) q t := by
  have empty (X u v : PTm n) : Γ ⊢[PRAAx] matEq
      (matMul (scaleMat (natCode M) (zeroMat u v) u v) X u v t) (zeroMat u t) u t :=
    matEq_trans (matMul_congr_left X u v t (scale_empty _ u v)) (matMul_zero_left u v t X)
  refine matEq_trans (action _ _ _ R A J p b t) (matEq_vcatMat ?_ (matEq_vcatMat ?_ (matEq_refl J p t)))
  · exact matAdd_congr_matEq (matEq_refl R p t)
      (matEq_trans (matSub_congr_matEq (empty A p b) (scaleMat_mul_right (natCode M) C J p p t))
        (matAdd_zero_left _ p t))
  exact matEq_trans (matSub_congr_matEq (matEq_refl A b t) (empty J b p)) (matSub_zero_right A b t)

#print axioms centre_action

end LeanProofs.IPRA.Analysis.RationalSplitColumn
