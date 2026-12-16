import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentLoss

/-! # Retractions onto the cyclic kernels

The joint retraction is the ordered product of the one-generator
retractions. Its trace counts the selected difference columns. -/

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
open RationalIndependentColumns (idempotent subst_idempotent complement selectedRank
  trace_of_retraction idempotent_trace fixes_right_mul product_idempotent loss_bound)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_id)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open GaussianRationalSyntheticBounds (natCode subst_natCode)

def cut (A m i : PTm n) := matMul (difference A m) (sectionMap A m i) m m m
def retract (T m i f : PTm n) := matMul (product T m f) (sections T m i f) m m m

ipra_subst cut
ipra_subst retract

theorem cut_idempotent (A m i : PTm n) (hi : Γ ⊢[PRAAx] le one i)
    (per : Γ ⊢[PRAAx] matEq (power A m i) (identityMat m) m m) :
    Γ ⊢[PRAAx] idempotent (cut A m i) m :=
  matEq_trans (matMul_assoc _ _ _ _ _ _ _) (section_apply A m i _ m hi (image_killed A m i _ m per))

theorem commute_cut {A B m : PTm n} (i : PTm n) (e : Γ ⊢[PRAAx] commutes B A m) :
    Γ ⊢[PRAAx] commutes B (cut A m i) m :=
  commute_mul (commute_difference e) (commute_section i e)

theorem commute_retract {T m f A : PTm n} (i : PTm n)
    (e : Γ ⊢[PRAAx] centralizes A T m f) :
    Γ ⊢[PRAAx] commutes (retract T m i f) (cut A m i) m :=
  commute_cut i (flip (commute_mul (commute_product e) (commute_sections i e)))

theorem retract_zero (T m i : PTm n) :
    Γ ⊢[PRAAx] matEq (retract T m i zero) (identityMat m) m m := by
  unfold retract
  ipra_rw [product_zero,sections_zero] using [subst_matEq,subst_matMul]
  exact matMul_id_left _ _ _

theorem retract_succ (T m i j : PTm n)
    (e : Γ ⊢[PRAAx] centralizes (entry T j) T m j) :
    Γ ⊢[PRAAx] matEq (retract T m i (succ j))
      (matMul (retract T m i j) (cut (entry T j) m i) m m m) m m := by
  let P := product T m j
  let Q := sections T m i j
  let D := difference (entry T j) m
  let C := sectionMap (entry T j) m i
  have swap := commute_cut i (flip (commute_sections i e))
  unfold retract
  ipra_rw [product_succ,sections_succ] using [subst_matEq,subst_matMul]
  refine matEq_trans (matMul_assoc P D _ m m m m) ?_
  refine matEq_trans ?_ (matEq_symm (matMul_assoc P Q _ m m m m))
  exact matMul_congr_right P m m m
    (matEq_trans (matEq_symm (matMul_assoc D C Q m m m m)) (matEq_symm swap))

theorem retract_fixes (T m i f : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T m f)
    (per : Γ ⊢[PRAAx] periodic T m i f) :
    Γ ⊢[PRAAx] matEq (matMul (retract T m i f) (product T m f) m m m) (product T m f) m m :=
  matEq_trans (matMul_assoc _ _ _ m m m m) (joint_section T m i f _ m hi e (product_joint T m i f e per))

theorem retract_trace (G T m i f : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] le one i) (e : Γ ⊢[PRAAx] commuting T m f)
    (per : Γ ⊢[PRAAx] periodic T m i f) :
    Γ ⊢[PRAAx] matTrace (retract T m i f) m ≐ natCode (selectedRank G (product T m f) m m) :=
  trace_of_retraction _ _ _ _ _ sym piv (retract_fixes T m i f hi e per)

#print axioms retract_succ
#print axioms retract_trace

end LeanProofs.IPRA.Analysis.RationalCyclicAction
