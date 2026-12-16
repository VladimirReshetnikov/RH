import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectionMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestAgreement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonSpan

/-! # Two integral splittings of a common kernel

The two systems of test rows may differ away from the equalizer.
On the common columns agreement suffices in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalBlockTriangular (zeroMat matAdd)
open RationalExceptionalImage (certificate)
open RationalIndependentColumns (same_width)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalProjectedLevel (transport)
open RationalSelectedTests (agreement)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V G G' b e m m' τ σ M f R R' : PTm n}

theorem kernel (x : Cut n) (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f) :
    Γ ⊢[PRAAx] matEq (matMul (matSub U V b b) x.common b b x.p) (zeroMat b x.p) b x.p ⋏
      matEq (matMul G x.common e b x.p) (zeroMat e x.p) e x.p := by
  unfold prepared at data
  ipra_rcases data as ⟨_,_,_,agree,kill,_,_⟩
  exact .andI (x.common_zero agree) kill

def same (x y : Cut n) (b m m' : PTm n) :=
  x.p ≐ y.p ⋏
  matEq (matMul x.common (x.commonCoords y.common b m y.p) b x.p y.p) y.common b y.p ⋏
  matEq (matMul y.common (y.commonCoords x.common b m' x.p) b y.p x.p) x.common b x.p

theorem same_kernel (x y : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (left : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f)
    (right : Γ ⊢[PRAAx] y.prepared P H U V G' b e m' σ M f)
    (hx : Γ ⊢[PRAAx] certificate (matMul G x.extra e b x.q) R e x.q)
    (hy : Γ ⊢[PRAAx] certificate (matMul G' y.extra e b y.q) R' e y.q)
    (ax : Γ ⊢[PRAAx] matEq (matMul G' x.common e b x.p) (matMul G x.common e b x.p) e x.p)
    (ay : Γ ⊢[PRAAx] matEq (matMul G' y.common e b y.p) (matMul G y.common e b y.p) e y.p) :
    Γ ⊢[PRAAx] x.same y b m m' := by
  have kx := x.kernel left
  have ky := y.kernel right
  have xy := x.span sp pp left hx ky.andE₁ (matEq_trans (matEq_symm ay) ky.andE₂)
  have yx := y.span sp pp right hy kx.andE₁ (matEq_trans ax kx.andE₂)
  have lx := x.first_inverse left.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have ly := y.first_inverse right.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact .andI (same_width lx ly xy yx) (.andI xy yx)

theorem projected_span (x y : Cut n) {Z Z' J j K : PTm n}
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (left : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f)
    (right : Γ ⊢[PRAAx] y.prepared P H U V G' b e m' σ M f)
    (hx : Γ ⊢[PRAAx] certificate (matMul G x.extra e b x.q) R e x.q)
    (hy : Γ ⊢[PRAAx] certificate (matMul G' y.extra e b y.q) R' e y.q)
    (eq : Γ ⊢[PRAAx] matEq G' (matAdd G (matMul K (matSub U V b b) e b b) e b) e b)
    (rx : Γ ⊢[PRAAx] matEq Z (matMul J x.common j b x.p) j x.p)
    (ry : Γ ⊢[PRAAx] matEq Z' (matMul J y.common j b y.p) j y.p) :
    Γ ⊢[PRAAx] x.p ≐ y.p ⋏
      matEq (matMul Z (x.commonCoords y.common b m y.p) j x.p y.p) Z' j y.p ⋏
      matEq (matMul Z' (y.commonCoords x.common b m' x.p) j y.p x.p) Z j x.p := by
  have h := x.same_kernel y sp pp left right hx hy
    (agreement eq (x.kernel left).andE₁) (agreement eq (y.kernel right).andE₁)
  exact .andI h.andE₁ (.andI (transport h.andE₂.andE₁ rx ry) (transport h.andE₂.andE₂ ry rx))

#print axioms projected_span

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
