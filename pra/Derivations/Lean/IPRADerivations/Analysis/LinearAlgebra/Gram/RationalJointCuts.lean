import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedSide
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairLattice

/-! # Two cut estimates for the computed pair discriminant

The prepared cuts and their minors give both directions of the
span comparison. Use the frame transition in each direction, then
apply the two lower estimates to the respective lattice cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalBlockTriangular (matAdd)
open RationalCommonIndex (pairValue transition)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalSupMetric (denominatorOf)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSelectedTests (forms)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O b j t e τ σ T M N f I I' : PTm n}

def value (x y : Side n) (J j t M : PTm n) :=
  pairValue x.columns x.map y.map x.target y.target J j t x.generators y.generators x.cut.p M

def compatible (x y : Side n) (H U V K b e : PTm n) :=
  matEq (forms H y.tests b e)
    (matAdd (forms H x.tests b e) (matMul K (matSub U V b b) e b b) e b) e b

structure Frame (n : ℕ) where
  move : PTm n
  quotient : PTm n
  inclusion : PTm n
  columns : PTm n
  width : PTm n
  values : PTm n
  coords : PTm n
  image : PTm n
  correction : PTm n

def Frame.valid (z : Frame n) (x y : Side n) (E F F' j t d M I : PTm n) :=
  transition x.columns x.map y.map x.target y.target E z.inclusion z.quotient F F' z.move
    z.columns z.values z.coords z.image z.correction j t d x.generators y.generators
    x.cut.p z.width M I

variable {K E F F' d : PTm n}

theorem costs (x y : Side n) (z w : Frame n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (ij : Γ ⊢[PRAAx] integerMatrix J j)
    (sj : Γ ⊢[PRAAx] symmetric J j) (pj : Γ ⊢[PRAAx] positivePivots J j)
    (hm : Γ ⊢[PRAAx] le one M)
    (left : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J O b j t e σ T M N f)
    (eq : Γ ⊢[PRAAx] x.compatible y H U V K b e)
    (forward : Γ ⊢[PRAAx] z.valid x y E F F' j t d M I)
    (back : Γ ⊢[PRAAx] w.valid y x E F' F j t d M I') :
    let D := x.value y J j t M
    let X := x.lattice j t M
    let Y := y.lattice j t M
    Γ ⊢[PRAAx] le one D ⋏
      le (D*denominatorOf (disc J X j x.cut.p)) (pw I two*magnitude (disc J X j x.cut.p)) ⋏
      le (D*denominatorOf (disc J Y j y.cut.p)) (pw I' two*magnitude (disc J Y j y.cut.p)) := by
  have lx := x.independent sh ph left
  have ly := y.independent sh ph right
  have span := x.cut.projected_span y.cut sp pp left.andE₁ right.andE₁ left.andE₂.andE₁
    right.andE₂.andE₁ eq left.andE₂.andE₂.andE₂.andE₁ right.andE₂.andE₂.andE₂.andE₁
  ipra_rcases span as ⟨size,xy,yx⟩
  have hx := left.andE₂.andE₂.andE₁.andE₂.andE₂.andE₂
  have hy := right.andE₂.andE₂.andE₁.andE₂.andE₂.andE₂
  exact RationalCommonIndex.pair_bounds ij sj pj lx ly size xy yx hm hx hy forward back

theorem joint (x y : Side n) (z w : Frame n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (ij : Γ ⊢[PRAAx] integerMatrix J j)
    (sj : Γ ⊢[PRAAx] symmetric J j) (pj : Γ ⊢[PRAAx] positivePivots J j)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (left : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J O b j t e σ T M N f)
    (eq : Γ ⊢[PRAAx] x.compatible y H U V K b e)
    (forward : Γ ⊢[PRAAx] z.valid x y E F F' j t d M I)
    (back : Γ ⊢[PRAAx] w.valid y x E F' F j t d M I') :
    let D := x.value y J j t M
    Γ ⊢[PRAAx] le one D ⋏ x.cut.checked P H U V b x.tail D I τ T M N f ⋏
      y.cut.checked P H U V b y.tail D I' σ T M N f := by
  have h := costs x y z w sp pp sh ph ij sj pj hm left right eq forward back
  exact .andI h.andE₁ (.andI (x.checked hb sh ph hm hn left h.andE₂.andE₁)
    (y.checked hb sh ph hm hn right h.andE₂.andE₂))

#print axioms joint

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
