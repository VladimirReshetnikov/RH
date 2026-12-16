import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryComplements

/-! # Pairing differences descend to the quotient by the equalizer

The two isometries factor the pairing difference through (V − U) X on
the left or through (U − V) Y on the right. Thus changing either family
by columns on which U and V agree preserves the pairing difference. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub matSub_congr_matEq matSub_self
  matMul_sub_left matMul_sub_right transpose_matSub)
open RationalMetricPairing (pairing pairing_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H U V b : PTm n}

theorem difference_image_left (X Y m : PTm n)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V b b) H b b) :
    Γ ⊢[PRAAx] matEq (pairingDifference G H U V X Y b m)
      (pairing G (matMul (matSub V U b b) X b b m) (matMul V Y b b m) b m) m m := by
  let T := matMul V Y b b m
  have tr := matEq_trans (transpose_congr_matEq (matMul_sub_left (Γ := Γ) V U X b b m))
    (transpose_matSub _ _ b m)
  have adj := matEq_trans (matMul_congr_left G m b b tr) (matMul_sub_left _ _ G m b b)
  have split := matEq_trans (matMul_congr_left T m b m adj) (matMul_sub_left _ _ T m b m)
  exact matEq_trans (matSub_congr_matEq (pairing_isometry G H V X Y b b m hv) (matEq_refl _ m m))
    (matEq_symm split)

theorem difference_image_right (X Y m : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b) :
    Γ ⊢[PRAAx] matEq (pairingDifference G H U V X Y b m)
      (pairing G (matMul U X b b m) (matMul (matSub U V b b) Y b b m) b m) m m := by
  refine matEq_trans (matSub_congr_matEq (pairing_isometry G H U X Y b b m hu) (matEq_refl _ m m)) ?_
  exact matEq_symm (matEq_trans (matMul_congr_right _ m b m (matMul_sub_left U V Y b b m))
    (matMul_sub_right _ _ _ m b m))

theorem difference_shear (X : PTm n) {A a m : PTm n}
    (ha : Γ ⊢[PRAAx] matEq (matMul U A a b m) (matMul V A a b m) a m) :
    Γ ⊢[PRAAx] matEq (matMul (matSub U V a b) (matAdd X A b m) a b m)
      (matMul (matSub U V a b) X a b m) a m := by
  have zero := matEq_trans (matMul_sub_left U V A a b m)
    (matEq_trans (matSub_congr_matEq ha (matEq_refl _ a m)) (matSub_self _ a m))
  exact matEq_trans (matMul_add_right _ X A a b m)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ a m) zero) (matAdd_zero_right _ a m))

theorem shear_invariance (G H U V X Y A B b m : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V b b) H b b)
    (ha : Γ ⊢[PRAAx] matEq (matMul U A b b m) (matMul V A b b m) b m)
    (hb : Γ ⊢[PRAAx] matEq (matMul U B b b m) (matMul V B b b m) b m) :
    Γ ⊢[PRAAx] matEq (pairingDifference G H U V (matAdd X A b m) (matAdd Y B b m) b m)
      (pairingDifference G H U V X Y b m) m m := by
  let Z := matAdd Y B b m
  have adj := matMul_congr_left G m b b (transpose_congr_matEq (difference_shear X (matEq_symm ha)))
  refine matEq_trans (difference_image_left _ Z m hv) (matEq_trans (matMul_congr_left _ m b m adj) ?_)
  refine matEq_trans (matEq_symm (difference_image_left X Z m hv)) ?_
  refine matEq_trans (difference_image_right X Z m hu) ?_
  exact matEq_trans (matMul_congr_right _ m b m (difference_shear Y hb))
    (matEq_symm (difference_image_right X Y m hu))

#print axioms difference_image_left
#print axioms difference_image_right
#print axioms difference_shear
#print axioms shear_invariance

end LeanProofs.IPRA.Analysis.PairedDiscriminants
