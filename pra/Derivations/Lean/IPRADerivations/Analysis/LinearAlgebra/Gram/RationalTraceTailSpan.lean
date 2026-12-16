import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockRank

/-! # The tail of a cut gives a basis of the difference image

The inverse cut reads the tail coordinates. Applying the difference
map kills every earlier column, so the tail spans its image. Its width
is the computed rational rank and hence counts the field blocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalBlockMatrices (subMat)
open RationalBlockRank (count)
open RationalIndependentColumns (right_of_equal_width imageLeft independent_of_image tail_span)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a P H U V G b e m τ M f k h i : PTm n}

theorem tail_image (x : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f) :
    let A := matSub U V b b
    let Y := matMul A x.last b b m
    let L := subMat x.inverse x.width zero m b
    let D := imageLeft P A x.last b b m
    Γ ⊢[PRAAx] matEq (matMul Y L b m b) A b b ⋏
      matEq (matMul D Y m b m) (identityMat m) m m := by
  unfold prepared at data
  ipra_rcases data as ⟨size,_,rank,agree,_,inv,_⟩
  have right := right_of_equal_width size inv
  have image := tail_span U V (x.head b) x.last x.inverse b b x.width m agree right
  exact .andI image (independent_of_image P _ x.last _ b b m sp pp rank image)

theorem tail_field (x : Cut n) (hh : Γ ⊢[PRAAx] le one h)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (sp : Γ ⊢[PRAAx] symmetric P (k*h)) (pp : Γ ⊢[PRAAx] positivePivots P (k*h))
    (data : Γ ⊢[PRAAx] x.prepared P H U V G (k*h) e (i*h) τ M f) :
    let b := k*h
    let m := i*h
    let A := matSub U V b b
    let Y := matMul A x.last b b m
    let L := subMat x.inverse x.width zero m b
    let D := imageLeft P A x.last b b m
    Γ ⊢[PRAAx] matEq (matMul A x.last b b m) Y b m ⋏
      matEq (matMul Y L b m b) A b b ⋏
      matEq (matMul D Y m b m) (identityMat m) m m ⋏
      count A k k h ≐ i := by
  intro b m A Y L D
  have image := x.tail_image sp pp data
  have rank := RationalBlockRank.rank field (isBlockAlgMat_sub hu hv) sp pp
  have size := rank.eqSymm.eqTrans (data.andE₂.andE₂.andE₁.eqTrans (mul_comm i h))
  exact .andI (matEq_refl Y b m) (.andI image.andE₁
    (.andI image.andE₂ (Common.mul_cancel_eq (Common.pos_of_one_le hh) size)))

#print axioms tail_image
#print axioms tail_field

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
