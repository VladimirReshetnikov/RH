import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSplitting

/-! # A left inverse for the computed integral kernel columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalIntegralProjection (read selected)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coords_head (P b m : PTm n) :
    let p := nullity P b m
    Γ ⊢[PRAAx] matEq (matMul (coords P b m) (head P b m) p m p) (identityMat p) p p :=
  (RationalKernelComplement.restrict (selected (Γ := Γ) P b m).andE₂.andE₂.andE₁
    (selected (proj P b m) m m) (read (proj P b m) m m)).andE₁

#print axioms coords_head

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
