import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceFlags

/-! # Standard image tests from separate occurrences in two flags

For every block from the cut to the last one, the image columns may
use all previous image columns and the standard columns up through
that block. The previous blocks then supply the shared tail. The
last occurrence supplies the remaining image condition directly. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockMatrices (subst_subMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X p d s j k t h : PTm n}

namespace RationalTailSystem

theorem split_steps (tail : Γ ⊢[PRAAx] k ≐ t*h)
    (rows : Γ ⊢[PRAAx] steps A B d j h (succ t)) :
    Γ ⊢[PRAAx] tailTest A B d j k ⋏ solvable A B d (j+k) h (j+k+h) := by
  dsimp only [tailTest,front]
  ipra_rw [tail] using [subst_solvable,subst_subMat]
  have last : Γ ⊢[PRAAx] lt t (succ t) := le_refl _
  exact .andI (tail_of_steps rows (le_of_lt last)) (step_at rows last)

end RationalTailSystem

namespace RationalIntegralPlane

open RationalTailSystem (steps subst_steps split_steps)

def flagSteps (X p d s j h : PTm n) :=
  let F := inclusions p h (s*h)
  steps (matMul X F d d (s*h+h)) F d (j*h) h (succ (monus s j))

theorem tests_of_steps (small : Γ ⊢[PRAAx] le j s)
    (rows : Γ ⊢[PRAAx] flagSteps X p d s j h) :
    Γ ⊢[PRAAx] flagTests X p d (j*h) (monus (s*h) (j*h)) h := by
  have width := (eq_add_of_le (mul_le_mul_right h small)).eqSymm
  have tail : Γ ⊢[PRAAx] monus (s*h) (j*h) ≐ monus s j*h := by
    apply add_left_cancel (a := j*h)
    exact width.eqTrans ((congrMul (eq_add_of_le small) (.eqRefl h)).eqTrans (by ipra_ring))
  dsimp only [flagSteps] at rows
  ipra_rw [←width] at rows using [subst_steps,subst_matMul,subst_inclusions]
  exact split_steps tail rows

#print axioms RationalTailSystem.split_steps
#print axioms tests_of_steps

end RationalIntegralPlane
end LeanProofs.IPRA.Analysis
