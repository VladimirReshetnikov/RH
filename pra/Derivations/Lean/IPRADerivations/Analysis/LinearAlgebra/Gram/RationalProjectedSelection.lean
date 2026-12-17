import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRemovalSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSaturatedSpan

/-! # Selecting before or after the integral projection

Move a column selection through the projection at the given rank.
This keeps full rank and the index in the saturation. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalCommonIndex (frameIndex)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {L T G Z S d m k t p : PTm n}

theorem saturated_span_at (size : Γ ⊢[PRAAx] rank T d t ≐ k)
    (left : Γ ⊢[PRAAx] matEq (matMul G L m d m) (identityMat m) m m)
    (span : Γ ⊢[PRAAx] matEq (matMul L Z d m t) T d t) :
    let U := basis T d t
    Γ ⊢[PRAAx] matEq (matMul L (matMul G U m d k) d m k) U d k := by
  have eq := saturated_span left span
  dsimp only at eq
  ipra_rw [size] at eq using [subst_matEq,subst_matMul]
  exact eq

theorem projected_selection (size : Γ ⊢[PRAAx] rank T d t ≐ k)
    (il : Γ ⊢[PRAAx] integerRect L d m) (is : Γ ⊢[PRAAx] integerRect S m p) :
    let U := basis T d t
    let R := reader T d t
    let W := matMul L S d m p
    let A := matMul (projectAway L T d m t) S d m p
    let B := removeColumns W U R d p k
    (Γ ⊢[PRAAx] rank A d p ≐ p) →
    (Γ ⊢[PRAAx] integerRect W d p ⋏ rank B d p ≐ p ⋏ frameIndex B d p ≐ frameIndex A d p) := by
  intro U R W A B full
  have iw := integer_mul il is
  ipra_rcases split_basis size as ⟨iu,ir,_⟩
  have ia := integer_mul (remove_integer il iu ir) is
  have eq := remove_mul (Γ := Γ) L U R S d m k p
  have code := project_at L m size
  ipra_rw [← code] at ia using [RationalIntegralBlocks.subst_integerRect,subst_matMul]
  ipra_rw [← code] at eq using [subst_matEq,subst_matMul]
  exact .andI iw (full_index_congr (remove_integer iw iu ir) ia (matEq_symm eq) full)

#print axioms saturated_span_at
#print axioms projected_selection

end LeanProofs.IPRA.Analysis.RationalFrameIndex
