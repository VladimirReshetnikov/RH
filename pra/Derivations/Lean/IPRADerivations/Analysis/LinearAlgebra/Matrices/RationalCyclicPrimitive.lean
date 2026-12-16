import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicOrbitSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Solving a cyclic difference equation

Summing the telescoping identities gives (I − T) B + S = i I,
where S is the i-term orbit sum and B the sum of its proper prefixes.
The right inverse on the kernel of S is therefore B / i. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_represents)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_one scaleMat_at
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat)
open RationalDivision (rationalEq_of_eq rationalEq_refl reciprocal subst_reciprocal)
open RationalNaturalScaling (scale_zero scale_succ divide_scale)

theorem exchange (A B C D m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B m k) (matAdd C D m k) m k)
      (matAdd (matAdd A C m k) (matAdd B D m k) m k) m k := by
  refine matEq_trans (matEq_symm (matAdd_assoc _ C D m k)) ?_
  refine matEq_trans ?_ (matAdd_assoc _ B D m k)
  refine matAdd_congr_matEq ?_ (matEq_refl _ _ _)
  exact matEq_trans (matAdd_assoc _ _ _ m k)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_comm _ _ _ _))
      (matEq_symm (matAdd_assoc _ _ _ m k)))

theorem prefix_step (T m i : PTm n)
    (ih : Γ ⊢[PRAAx] matEq (matAdd (matMul (difference T m) (primitive T m i) m m m)
      (orbitSum T m i) m m) (scaleMat (natCode i) (identityMat m) m m) m m) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul (difference T m) (primitive T m (succ i)) m m m)
      (orbitSum T m (succ i)) m m) (scaleMat (natCode (succ i)) (identityMat m) m m) m m := by
  ipra_rw [orbit_succ,primitive_succ] using [subst_matEq,subst_matAdd,subst_matMul]
  refine matEq_trans (matAdd_congr_matEq (matMul_add_right _ _ _ m m m) (matEq_refl _ _ _)) ?_
  exact matEq_trans (exchange _ _ _ _ m m)
    (matEq_trans (matAdd_congr_matEq ih (geometric T m i)) (scale_succ _ _ _ _))

theorem prefix_identity (T m i : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul (difference T m) (primitive T m i) m m m)
      (orbitSum T m i) m m) (scaleMat (natCode i) (identityMat m) m m) m m := by
  ipra_binduct i using [subst_matEq,subst_matAdd,subst_matMul,subst_orbitSum,subst_difference,
    subst_primitive,subst_scaleMat,subst_natCode,subst_identityMat]
  · ipra_rw [orbit_zero,primitive_zero] using [subst_matEq,subst_matAdd,subst_matMul]
    exact matEq_trans (matAdd_zero_right _ _ _)
      (matEq_trans (matMul_zero_right _ _ _ _) (matEq_symm (scale_zero _ _ _)))
  · ipra_step [ih]
    exact prefix_step _ _ _ ih

def killed (T m i Y k : PTm n) := matEq (matMul (orbitSum T m i) Y m m k) (zeroMat m k) m k

def sectionMap (T m i : PTm n) := scaleMat (reciprocal (natCode i)) (primitive T m i) m m

ipra_subst killed
ipra_subst sectionMap

theorem scaled_section (T m i Y k : PTm n) (h : Γ ⊢[PRAAx] killed T m i Y k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (difference T m) (primitive T m i) m m m) Y m m k)
      (scaleMat (natCode i) Y m k) m k := by
  refine matEq_trans (matEq_symm (matAdd_zero_right _ m k)) ?_
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm h)) ?_
  refine matEq_trans (matEq_symm (matMul_add_left _ _ Y m m k)) ?_
  refine matEq_trans (matMul_congr_left Y m m k (prefix_identity T m i)) ?_
  exact matEq_trans (scaleMat_mul_right _ _ Y m m k)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left Y m k))

theorem section_apply (T m i Y k : PTm n) (hi : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] killed T m i Y k) :
    Γ ⊢[PRAAx] matEq (matMul (difference T m) (matMul (sectionMap T m i) Y m m k) m m k) Y m k := by
  refine matEq_trans (matEq_symm (matMul_assoc _ _ Y m m m k)) ?_
  refine matEq_trans (matMul_congr_left Y m m k (scaleMat_mul_left _ _ _ m m m)) ?_
  refine matEq_trans (scaleMat_mul_right _ _ Y m m k) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (scaled_section T m i Y k h))
    (divide_scale i Y m k hi)

theorem cyclic_kernel (T m i Y k : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) (period : Γ ⊢[PRAAx] matEq (power T m i) (identityMat m) m m) :
    let eq := matEq (matMul (difference T m) (matMul (sectionMap T m i) Y m m k) m m k) Y m k
    Γ ⊢[PRAAx] (killed T m i Y k ⟶ eq) ⋏ (eq ⟶ killed T m i Y k) := by
  intro eq
  refine .andI (.impI (section_apply T m i Y k hi.wk .hyp0)) (.impI ?_)
  exact matEq_trans (matMul_congr_right _ m m k (matEq_symm (Prf.hyp0 (φ := eq))))
    (image_killed T m i _ k period.wk)

#print axioms prefix_identity
#print axioms cyclic_kernel

end LeanProofs.IPRA.Analysis.RationalCyclicAction
