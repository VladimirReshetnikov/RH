import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldFlagBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagCharacter

/-! # A field-linear common shear from the two block scans -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockPartitions (upper lower)
open RationalBlockRank (projection leftProjection
  field_compose upper_field lower_field projection_field left_projection_field
  projection_zero left_projection_zero)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalLocalInversion (scaleMat subst_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B u v j h L P : PTm n}

def fieldShear (E a A B U V u j h : PTm n) :=
  isBlockAlgMat E a (j+one) u h U ⋏ isBlockAlgMat E a (j+one) u h V ⋏
    commonShear A B U V (u*h) (j*h+h)

ipra_subst fieldShear [subst_isBlockAlgMat,subst_commonShear]

theorem scale_field_shear {U V : PTm n} (s : PTm n)
    (ok : Γ ⊢[PRAAx] fieldShear E a A B U V u j h) :
    let scaled := fun X => scaleMat s X (j*h+h) (u*h)
    Γ ⊢[PRAAx] fieldShear E a A B (scaled U) (scaled V) u j h := by
  intro scaled
  have linear {X : PTm n} (hx : Γ ⊢[PRAAx] isBlockAlgMat E a (j+one) u h X) :
      Γ ⊢[PRAAx] isBlockAlgMat E a (j+one) u h (scaled X) := by
    have width : Γ ⊢[PRAAx] j*h+h ≐ (j+one)*h := by ipra_ring
    unfold scaled
    ipra_rw [width] using [subst_isBlockAlgMat,subst_scaleMat]
    exact isBlockAlgMat_scale s hx
  exact .andI (linear ok.andE₁) (.andI (linear ok.andE₂.andE₁) (scale_shear s ok.andE₂.andE₂))

theorem field_shear {W : PTm n} (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (pos : Γ ⊢[PRAAx] lt (j+one) v) :
    let d := u*h
    let w := j*h+h
    let k := j+one+(j+one)
    let P := projection (system B A d w w) u k h
    let L := leftProjection (system A B d w w) u k h
    let U := shearRows (upper w w) P W L d w
    let V := shearRows (lower w w) P W L d w
    (Γ ⊢[PRAAx] isBlockAlgMat E a k u h W) →
    (Γ ⊢[PRAAx] fieldShear E a A B U V u j h) := by
  intro d w k P L U V hw
  have width : Γ ⊢[PRAAx] w ≐ (j+one)*h := by unfold w; ipra_ring
  have cols : Γ ⊢[PRAAx] w+w ≐ k*h := by unfold w k; ipra_ring
  have alg := (isRatField_comm field).andE₁
  have ab := system_field ha hb (le_of_lt pos) width
  have ba := system_field hb ha (le_of_lt pos) width
  have hp := projection_field field ab
  have hl := left_projection_field field ba
  have ker : Γ ⊢[PRAAx] matEq (matMul (system B A d w w) P d (w+w) (w+w))
      (zeroMat d (w+w)) d (w+w) := by
    ipra_rw [cols] using [subst_matEq,subst_matMul,subst_zeroMat]
    exact projection_zero field ab
  have nil : Γ ⊢[PRAAx] matEq (matMul L (system A B d w w) d d (w+w))
      (zeroMat d (w+w)) d (w+w) := by
    ipra_rw [cols] using [subst_matEq,subst_matMul,subst_zeroMat]
    exact left_projection_zero field ba
  exact .andI (shear_field alg (upper_field alg width width) hp hw hl width)
    (.andI (shear_field alg (lower_field alg width width) hp hw hl width)
      (common_shear_of_projections W ker (kills_of_system nil)))

#print axioms scale_field_shear
#print axioms field_shear

end LeanProofs.IPRA.Analysis.RationalTailSystem
