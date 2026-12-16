import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicImage

/-! # The joint orbit kernel is the image of the product of differences

For a finite list of commuting operators whose orders divide i,
the reversed product of sections gives a uniform preimage for
every matrix satisfying the orbit equations. No orbit decomposition
or independence of the generators is needed. -/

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

theorem extend_sections (T m i j Y k : PTm n)
    (hi : Γ ⊢[PRAAx] le one i)
    (e : Γ ⊢[PRAAx] centralizes (entry T j) T m j)
    (h : Γ ⊢[PRAAx] killed (entry T j) m i Y k)
    (ih : Γ ⊢[PRAAx] matEq (matMul (product T m j) (matMul (sections T m i j) Y m m k) m m k) Y m k) :
    Γ ⊢[PRAAx] matEq (matMul (product T m (succ j))
      (matMul (sections T m i (succ j)) Y m m k) m m k) Y m k := by
  let P := product T m j
  let Q := sections T m i j
  let A := entry T j
  have next : Γ ⊢[PRAAx] killed A m i (matMul Q Y m m k) k :=
    transport_zero (flip (commute_sum i (flip (commute_sections i e)))) h
  ipra_rw [product_succ,sections_succ] using [subst_matEq,subst_matMul]
  refine matEq_trans (matMul_assoc P _ _ m m m k) (matEq_trans (matMul_congr_right P m m k ?_) ih)
  exact matEq_trans (matMul_congr_right _ m m k (matMul_assoc _ Q Y m m m k))
    (section_apply A m i _ k hi next)

theorem joint_section (T m i f Y k : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T m f)
    (h : Γ ⊢[PRAAx] joint T m i f Y k) :
    Γ ⊢[PRAAx] matEq (matMul (product T m f) (matMul (sections T m i f) Y m m k) m m k) Y m k := by
  ipra_binduct_upto f using [subst_matEq,subst_matMul,subst_product,subst_sections]
  · ipra_rw [product_zero,sections_zero] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_id_left _ m k) (matMul_id_left Y m k)
  · ipra_step [ih,hj] with [hi,e,h] using
      [subst_matEq,subst_matMul,subst_product,subst_sections,subst_commuting,subst_joint]
    exact extend_sections _ _ _ _ _ _ hi (commuting_at e hj) (joint_at h hj) ih

theorem kernel_eq_image (T m i f Y k : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T m f)
    (per : Γ ⊢[PRAAx] periodic T m i f) :
    let solved := matEq (matMul (product T m f) (matMul (sections T m i f) Y m m k) m m k) Y m k
    Γ ⊢[PRAAx] (joint T m i f Y k ⟶ solved) ⋏ (solved ⟶ joint T m i f Y k) := by
  intro solved
  exact .andI (.impI (joint_section T m i f Y k hi.wk e.wk .hyp0))
    (.impI (joint_image T m i f _ Y k e.wk per.wk .hyp0))

#print axioms joint_section
#print axioms kernel_eq_image

end LeanProofs.IPRA.Analysis.RationalCyclicAction
