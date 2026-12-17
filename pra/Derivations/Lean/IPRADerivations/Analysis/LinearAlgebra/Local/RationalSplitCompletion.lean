import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralSplitting

/-! # Completing a prescribed split injection to an integral basis

Select columns of the complementary idempotent. Keeping the given
injection and reader fixed allows a subsequent change of the order
of summands, including insertion of a border. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalIntegralBlocks (integerRect integer_mul subst_integerRect)
open RationalIntegralProjection (rank sectionOf selected read)
open RationalKernelComplement (complement integral restrict)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X b p m : PTm n}

def rest (A X b p : PTm n) :=
  let E := complement A X b p
  matMul E (sectionOf E b b) b b (rank E b b)

def restRows (A X b p : PTm n) :=
  RationalIntegralProjection.map (complement A X b p) b b

theorem rest_width (dim : Γ ⊢[PRAAx] p+m ≐ b)
    (xa : Γ ⊢[PRAAx] matEq (matMul X A p b p) (identityMat p) p p) :
    Γ ⊢[PRAAx] rank (complement A X b p) b b ≐ m := by
  let E := complement A X b p
  ipra_rcases restrict xa (selected E b b) (read E b b) as ⟨yv,ya,xv,sum⟩
  have size := RationalSplitWidth.width (RationalSplitBlocks.right sum)
    (RationalSplitBlocks.left yv ya xv xa)
  exact add_right_cancel (size.eqSymm.eqTrans (dim.eqSymm.eqTrans (add_comm p m)))

theorem rest_basis (dim : Γ ⊢[PRAAx] p+m ≐ b)
    (ia : Γ ⊢[PRAAx] integerRect A b p) (ix : Γ ⊢[PRAAx] integerRect X p b)
    (xa : Γ ⊢[PRAAx] matEq (matMul X A p b p) (identityMat p) p p) :
    let V := rest A X b p
    let Y := restRows A X b p
    Γ ⊢[PRAAx] integerRect V b m ⋏ integerRect Y m b ⋏
      matEq (matMul X V p b m) (zeroMat p m) p m ⋏
      matEq (matMul Y A m b p) (zeroMat m p) m p ⋏
      matEq (matMul Y V m b m) (identityMat m) m m := by
  intro V Y
  let E := complement A X b p
  let r := rank E b b
  have sel := selected (Γ := Γ) E b b
  ipra_rcases restrict xa sel (read E b b) as ⟨yv,ya,xv,_⟩
  have facts : Γ ⊢[PRAAx] integerRect V b r ⋏ integerRect Y r b ⋏
      matEq (matMul X V p b r) (zeroMat p r) p r ⋏
      matEq (matMul Y A r b p) (zeroMat r p) r p ⋏
      matEq (matMul Y V r b r) (identityMat r) r r :=
    .andI (integer_mul (integral ix ia) sel.andE₂.andE₁) (.andI sel.andE₁ (.andI xv (.andI ya yv)))
  have size : Γ ⊢[PRAAx] r ≐ m := rest_width dim xa
  ipra_rw [size] at facts using [subst_integerRect,subst_matEq,subst_matMul,subst_zeroMat,subst_identityMat]
  exact facts

#print axioms rest_width
#print axioms rest_basis

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
