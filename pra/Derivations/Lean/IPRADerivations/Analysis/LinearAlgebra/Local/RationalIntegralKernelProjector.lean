import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSplitting

/-! # An integral projector onto the kernel of an arbitrary rational matrix

Use the section of the integral image. The complementary projection
is integral at every prime, even if the original matrix has denominators.
It acts as the identity on every rational solution of the system. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (selected read rank sectionOf)
open RationalKernelComplement (integral fixes_kernel kill_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X b m k : PTm n}

theorem proj_integer (P b m : PTm n) :
    Γ ⊢[PRAAx] integerRect (proj P b m) m m := by
  have a := selected (Γ := Γ) P b m
  exact integral a.andE₁ a.andE₂.andE₁

theorem proj_kills (P b m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul P (proj P b m) b m m) (zeroMat b m) b m := by
  have a := selected (Γ := Γ) P b m
  have z := kill_left a.andE₂.andE₂.andE₁
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm a.andE₂.andE₂.andE₂)) ?_
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ z) (matMul_zero_right _ _ _ _))

theorem proj_fixes (z : Γ ⊢[PRAAx] matEq (matMul P X b m k) (zeroMat b k) b k) :
    Γ ⊢[PRAAx] matEq (matMul (proj P b m) X m m k) X m k := by
  apply fixes_kernel
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm (read P b m))) ?_
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ z) (matMul_zero_right _ _ _ _))

#print axioms proj_integer
#print axioms proj_kills
#print axioms proj_fixes

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
