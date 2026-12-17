import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagFieldShear
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagFieldTest

/-! # One character value on a field-linear shear suffices at each position

Use block projections on the two flags. The retraction of the
projected difference gives the weight. Scale both descriptions of
the resulting common shear before reading the character. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockPartitions (upper lower)
open RationalBlockRank (projection leftProjection trace_test_field projection_field left_projection_field)
open RationalCharacterTest (testScale)
open RationalDivision (subtract)
open RationalLocalInversion (scaleMat)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B u v j h : PTm n}

def fieldProbe (A B u j h : PTm n) :=
  let d := u*h
  let w := j*h+h
  let k := j+one+(j+one)
  let P := projection (system B A d w w) u k h
  let L := leftProjection (system A B d w w) u k h
  probe A B P L u j h

theorem probe_shear (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (pos : Γ ⊢[PRAAx] lt (j+one) v) :
    let d := u*h
    let w := j*h+h
    let k := j+one+(j+one)
    let P := projection (system B A d w w) u k h
    let L := leftProjection (system A B d w w) u k h
    let W := testWeight A B P L u j h
    let U := shearRows (upper w w) P W L d w
    let V := shearRows (lower w w) P W L d w
    let s := testScale (subtract (rootTrace A U d (j*h) h) (rootTrace B V d (j*h) h))
    let X := scaleMat s U w d
    let Y := scaleMat s V w d
    (Γ ⊢[PRAAx] fieldShear E a A B X Y u j h) ∧
    (fieldProbe A B u j h =
      (denominatorOf (subtract (rootTrace A X d (j*h) h) (rootTrace B Y d (j*h) h)) ≐ one)) := by
  intro d w k P L W U V s X Y
  have width : Γ ⊢[PRAAx] w ≐ (j+one)*h := by unfold w; ipra_ring
  have hp := projection_field field (system_field ha hb (le_of_lt pos) width)
  have hl := left_projection_field field (system_field hb ha (le_of_lt pos) width)
  have both := projected_field field ha hb pos hp hl
  have hw : Γ ⊢[PRAAx] isBlockAlgMat E a k u h W :=
    trace_test_field field both.andE₁ both.andE₂
  exact ⟨scale_field_shear s (field_shear field ha hb pos hw),rfl⟩

theorem agreement_of_field_probe (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (pos : Γ ⊢[PRAAx] lt (j+one) v)
    (ok : Γ ⊢[PRAAx] fieldProbe A B u j h) :
    Γ ⊢[PRAAx] agreement A B (u*h) (j*h) h := by
  have width : Γ ⊢[PRAAx] j*h+h ≐ (j+one)*h := by ipra_ring
  have cols : Γ ⊢[PRAAx] j*h+h+(j*h+h) ≐ (j+one+(j+one))*h := by ipra_ring
  have hp := projection_field field (system_field ha hb (le_of_lt pos) width)
  have hl := left_projection_field field (system_field hb ha (le_of_lt pos) width)
  exact agreement_of_block_projections cols (equal_of_probe field ha hb pos hp hl ok)

#print axioms probe_shear
#print axioms agreement_of_field_probe

end LeanProofs.IPRA.Analysis.RationalTailSystem
