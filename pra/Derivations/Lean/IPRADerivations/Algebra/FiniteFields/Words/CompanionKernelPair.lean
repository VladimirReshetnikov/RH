import IPRADerivations.Algebra.FiniteFields.Words.CompanionBlocks
import IPRADerivations.Algebra.FiniteFields.Words.CompanionKernelImages
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryTranspose

/-! # Kernel image counts for companion block actions

The original column coordinates use transposed companion blocks.
The dual coordinates use the original blocks. Both actions have the
full number of intertwiners, also for a degree-one extension.
-/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {k : ℕ} {Γ : List (Fm PTm k)} {p f H Y : PTm k}

def dualBlocks (p f H n : PTm k) :=
  transpose p (f*n) (f*n) (companionBlocks p f H n)

ipra_subst dualBlocks [subst_transpose,subst_companionBlocks]

theorem transpose_dualBlocks (n : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] transpose p (f*n) (f*n) (dualBlocks p f H n) ≐ companionBlocks p f H n :=
  transpose_transpose (pos hf) (copies_lt f n (companionMatrix p f H) (pos hf))

theorem companion_blocks_full (n : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] homCount p (f*n) f (companionBlocks p f H n) (companionMatrix p f H) ≐ pw p (f*n) :=
  (companion_blocks_count n hf).eqTrans (pw_pow p f n)

theorem dual_blocks_full (n : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] homCount p (f*n) f (dualBlocks p f H n) (companionMatrix p f H) ≐ pw p (f*n) :=
  (primary_tests_transpose hf (copies_lt f n (companionMatrix p f H) (pos hf))).andE₁.eqTrans
    (companion_blocks_full n hf)

theorem standard_kernel_image_pair (n h j : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (e : Γ ⊢[PRAAx] mul p (f*(n+h)) (f*(n+h)) (f*n) (dualBlocks p f H (n+h)) Y ≐
      mul p (f*(n+h)) (f*n) (f*n) Y (dualBlocks p f H n)) :
    Γ ⊢[PRAAx] kernelImagePair p f H (f*(n+h)) (f*n) h Y
      (dualBlocks p f H n) (companionBlocks p f H (n+h)) j := by
  have back := transpose_dualBlocks (n+h) hf
  have dual : Γ ⊢[PRAAx] homCount p (f*(n+h)) f
      (transpose p (f*(n+h)) (f*(n+h)) (dualBlocks p f H (n+h))) (companionMatrix p f H) ≐
      pw p (f*(n+h)) := by
    ipra_rw [back] using [subst_homCount]
    exact companion_blocks_full (n+h) hf
  have pair := kernel_image_pair j hf (IPRA.mul_add f n h) e (dual_blocks_full n hf) dual
  ipra_rw [back] at pair using [subst_kernelImagePair]
  exact pair

#print axioms dual_blocks_full
#print axioms standard_kernel_image_pair

end LeanProofs.IPRA.Algebra.FiniteFields
