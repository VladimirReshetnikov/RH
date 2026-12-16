import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixForm
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueSeparation

/-! # The computed form detects the kernel of the packed matrix

The entire image is bounded by construction, even for a noncanonical
input vector. Testing the image against all packed vectors therefore
detects literal equality to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R Q : PTm 2} {q k s t v : PTm n}

theorem dot_zero (q k x : PTm n) : Γ ⊢[PRAAx] dot q k x zero ≐ zero := by
  unfold dot
  apply sum_zero_of_bounded
  ipra_enter [_hi]
  refine (product_at _ _ _ _).eqTrans ?_
  unfold digit
  ipra_rw [quo_zero,rem_zero,mul_zero]

private theorem matrix_kernel_test (R : PTm 2) (k s v : PTm n)
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q) :
    let A := inst2 (zeroKernel (matrixForm R Q) Q) s (pairT v (pairT k t))
    let F := zeroForm (matrixForm R Q) (pw q k) q (argument s v k t)
    Γ ⊢[PRAAx] ((A ≐ one) ⟶ F) ⋏ (F ⟶ (A ≐ one)) := by
  have e := zeroKernel_one (Γ := Γ) (matrixForm R Q) Q s v k t
  dsimp only at e
  ipra_rw [read] at e using [subst_zeroForm]
  exact e

theorem image_zero_of_kernel (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] le one (inst2 (zeroKernel (matrixForm R Q) Q) s (pairT v (pairT k t)))) :
    Γ ⊢[PRAAx] blockImage R q k s t v ≐ zero := by
  have bit := le_antisymm (zeroKernel_le_one _ _ _ _) h
  have row := ((matrix_kernel_test R k s v read).andE₁.impE bit).allOpen
  simp only [Syn.shift,subst_ap2,subst_argument] at row
  refine dot_separates hq (matVec_lt _ _ _ _ (le_trans Common.one_le_two hq)) ?_
  ipra_enter [hi] with [read] using [subst_dot,subst_matVec,subst_inst2]
  exact (congrAp2 remF (matrixForm_at R _ _ _ _ read).eqSymm (.eqRefl _)).eqTrans (row.wk.impE hi)

theorem kernel_of_image_zero (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (h : Γ ⊢[PRAAx] blockImage R q k s t v ≐ zero) :
    Γ ⊢[PRAAx] le one (inst2 (zeroKernel (matrixForm R Q) Q) s (pairT v (pairT k t))) := by
  refine le_congr (.eqRefl _) ((matrix_kernel_test R k s v read).andE₂.impE ?_).eqSymm (le_refl one)
  unfold zeroForm
  ipra_enter [_hi] with [read,h] using [subst_blockImage,subst_inst2,subst_argument]
  ipra_rw [matrixForm_at R _ _ _ _ read,h,dot_zero,rem_zero] using [subst_dot]

#print axioms image_zero_of_kernel
#print axioms kernel_of_image_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
