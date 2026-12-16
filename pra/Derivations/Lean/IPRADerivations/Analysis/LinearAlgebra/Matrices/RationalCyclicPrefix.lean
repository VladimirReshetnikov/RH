import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicFamily

/-! # Moving a generator through earlier factors -/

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

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalLocalInversion (scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalDivision (rationalEq_refl)

theorem commute_section {A T m : PTm n} (i : PTm n) (e : Γ ⊢[PRAAx] commutes A T m) :
    Γ ⊢[PRAAx] commutes A (sectionMap T m i) m :=
  matEq_trans (scaleMat_mul_left _ _ _ m m m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (commute_primitive i e))
      (matEq_symm (scaleMat_mul_right _ _ _ m m m)))

theorem commute_product {A T m f : PTm n} (h : Γ ⊢[PRAAx] centralizes A T m f) :
    Γ ⊢[PRAAx] commutes A (product T m f) m := by
  ipra_binduct_upto f using [subst_commutes,subst_product]
  · ipra_rw [product_zero] using [subst_commutes]
    exact commute_id _ _
  · ipra_step [ih,hj] with [h] using [subst_centralizes,subst_commutes,subst_product]
    ipra_rw [product_succ] using [subst_commutes]
    exact commute_mul ih (commute_difference (centralizes_at h hj))

theorem commute_sections {A T m f : PTm n} (i : PTm n) (h : Γ ⊢[PRAAx] centralizes A T m f) :
    Γ ⊢[PRAAx] commutes A (sections T m i f) m := by
  ipra_binduct_upto f using [subst_commutes,subst_sections]
  · ipra_rw [sections_zero] using [subst_commutes]
    exact commute_id _ _
  · ipra_step [ih,hj] with [h] using [subst_centralizes,subst_commutes,subst_sections]
    ipra_rw [sections_succ] using [subst_commutes]
    exact commute_mul (commute_section _ (centralizes_at h hj)) ih

theorem transport_zero {A B X m k : PTm n}
    (e : Γ ⊢[PRAAx] commutes A B m)
    (h : Γ ⊢[PRAAx] matEq (matMul A X m m k) (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul B X m m k) m m k) (zeroMat m k) m k :=
  matEq_trans (matEq_symm (matMul_assoc A B X m m m k))
    (matEq_trans (matMul_congr_left X m m k e)
    (matEq_trans (matMul_assoc B A X m m m k)
    (matEq_trans (matMul_congr_right B m m k h) (matMul_zero_right m m k B))))

theorem new_constraint {T m i j : PTm n}
    (e : Γ ⊢[PRAAx] centralizes (entry T j) T m j)
    (period : Γ ⊢[PRAAx] matEq (power (entry T j) m i) (identityMat m) m m) :
    Γ ⊢[PRAAx] killed (entry T j) m i (product T m (succ j)) m := by
  ipra_rw [product_succ] using [subst_killed]
  exact transport_zero (flip (commute_sum i (flip (commute_product e))))
    (annihilate _ _ _ period)

theorem old_constraint {T m i j A : PTm n}
    (h : Γ ⊢[PRAAx] killed A m i (product T m j) m) :
    Γ ⊢[PRAAx] killed A m i (product T m (succ j)) m := by
  ipra_rw [product_succ] using [subst_killed]
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ m m m m))
    (matEq_trans (matMul_congr_left _ m m m h) (matMul_zero_left _ _ _ _))

#print axioms new_constraint
#print axioms commute_sections

end LeanProofs.IPRA.Analysis.RationalCyclicAction
