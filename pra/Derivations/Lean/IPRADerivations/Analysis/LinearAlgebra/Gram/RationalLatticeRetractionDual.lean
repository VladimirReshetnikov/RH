import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRestrictionFlags

/-! # Recovering projected and dual rows from a restricted isometry

Equality of two restrictions determines both sets of rows. For
the dual rows, multiply by the transpose of the common restriction
and cancel using its modular inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {B P X Y G U V H p a d t : PTm n}

theorem rectKey_left_cancel (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integerRect U d d)
    (v : Γ ⊢[PRAAx] integerRect V d d) (e : Γ ⊢[PRAAx] unitProduct V U p d)
    (x : Γ ⊢[PRAAx] integerRect X d t) (y : Γ ⊢[PRAAx] integerRect Y d t)
    (h : Γ ⊢[PRAAx] rectKey (matMul U X d d t) d t p ≐ rectKey (matMul U Y d d t) d t p) :
    Γ ⊢[PRAAx] rectKey X d t p ≐ rectKey Y d t p := by
  have undo {Z : PTm n} (z : Γ ⊢[PRAAx] integerRect Z d t) :=
    (rectKey_assoc hp v u z).eqSymm.eqTrans
      ((rectKey_mul_right hp (integer_mul v u) (integer_identity d) z e).eqTrans (rectKey_id_left hp z))
  exact (undo x).eqSymm.eqTrans ((rectKey_mul_left hp v (integer_mul u x) (integer_mul u y) h).eqTrans (undo y))

theorem rectKey_cancel (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integerRect U d d)
    (e : Γ ⊢[PRAAx] unitAt U p d) (x : Γ ⊢[PRAAx] integerRect X d t)
    (y : Γ ⊢[PRAAx] integerRect Y d t)
    (h : Γ ⊢[PRAAx] rectKey (matMul U X d d t) d t p ≐ rectKey (matMul U Y d d t) d t p) :
    Γ ⊢[PRAAx] rectKey X d t p ≐ rectKey Y d t p :=
  rectKey_left_cancel hp u (inverseCandidate_integer _ _ _) e.andE₂ x y h

theorem rectKey_cancel_transpose (hp : Γ ⊢[PRAAx] le one p) (u : Γ ⊢[PRAAx] integerRect U d d)
    (e : Γ ⊢[PRAAx] unitAt U p d) (x : Γ ⊢[PRAAx] integerRect X d t)
    (y : Γ ⊢[PRAAx] integerRect Y d t)
    (h : Γ ⊢[PRAAx] rectKey (matMul (transpose U d d) X d d t) d t p ≐
      rectKey (matMul (transpose U d d) Y d d t) d t p) :
    Γ ⊢[PRAAx] rectKey X d t p ≐ rectKey Y d t p := by
  have v := inverseCandidate_integer (Γ := Γ) U p d
  refine rectKey_left_cancel hp (integer_transpose u) (integer_transpose v) ?_ x y h
  exact (rectKey_transpose_mul hp u v).eqSymm.eqTrans
    ((rectKey_transpose hp (integer_mul u v) (integer_identity d) e.andE₁).eqTrans
      (rectKey_congr hp (integer_transpose (integer_identity d)) (integer_identity d)
        (RationalBlockTriangular.transpose_identityMat d)))

theorem paired_restrict (hp : Γ ⊢[PRAAx] le one p) (g : Γ ⊢[PRAAx] integerRect G a a)
    (b : Γ ⊢[PRAAx] integerRect B a d) (u : Γ ⊢[PRAAx] integerRect U d d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (e : Γ ⊢[PRAAx] preservesForm G X p a)
    (w : Γ ⊢[PRAAx] rectKey (matMul B U a d d) a d p ≐ rectKey (matMul X B a a d) a d p) :
    Γ ⊢[PRAAx] rectKey (matMul (transpose U d d)
      (matMul (pairedRows G B a d) X d a a) d d a) d a p ≐ rectKey (pairedRows G B a d) d a p := by
  have ut := integer_transpose u
  have bt := integer_transpose b
  have z := integer_mul x b
  have comp := (rectKey_transpose_mul hp b u).eqSymm.eqTrans (rectKey_transpose hp (integer_mul b u) z w)
  have row := (rectKey_assoc hp ut bt g).eqSymm.eqTrans
    (rectKey_mul_right hp (integer_mul ut bt) (integer_transpose z) g comp)
  exact (rectKey_assoc hp ut (pairedRows_integer g b) x).eqSymm.eqTrans
    ((rectKey_mul_right hp (integer_mul ut (pairedRows_integer g b)) (pairedRows_integer g z) x row).eqTrans
      (paired_transport hp g x b e))

theorem restriction_rows_equal (hp : Γ ⊢[PRAAx] le one p)
    (g : Γ ⊢[PRAAx] integerRect G a a) (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (y : Γ ⊢[PRAAx] integerRect Y a a)
    (ux : Γ ⊢[PRAAx] unitAt X p a)
    (gx : Γ ⊢[PRAAx] preservesForm G X p a) (gy : Γ ⊢[PRAAx] preservesForm G Y p a)
    (cx : Γ ⊢[PRAAx] commutes X (matMul B P a d a) p a)
    (cy : Γ ⊢[PRAAx] commutes Y (matMul B P a d a) p a)
    (w : Γ ⊢[PRAAx] rectKey (restrictTo B P X a d) d d p ≐ rectKey (restrictTo B P Y a d) d d p) :
    Γ ⊢[PRAAx] (rectKey (matMul P X d a a) d a p ≐ rectKey (matMul P Y d a a) d a p) ⋏
      (rectKey (matMul (pairedRows G B a d) X d a a) d a p ≐
        rectKey (matMul (pairedRows G B a d) Y d a a) d a p) := by
  have b := r.andE₁
  have v := r.andE₂.andE₁
  have u := restrict_integer r x
  have z := restrict_integer r y
  have hg := pairedRows_integer g b
  refine .andI ((restrict_projection hp r x cx).eqSymm.eqTrans
    ((rectKey_mul_right hp u z v w).eqTrans (restrict_projection hp r y cy))) ?_
  have hb := (rectKey_mul_left hp b u z w).eqTrans (restrict_basis hp r y cy)
  exact rectKey_cancel_transpose hp u (restrict_unit hp r x cx ux) (integer_mul hg x) (integer_mul hg y)
    ((paired_restrict hp g b u x gx (restrict_basis hp r x cx)).eqTrans (paired_restrict hp g b u y gy hb).eqSymm)

#print axioms restriction_rows_equal

end LeanProofs.IPRA.Analysis.RationalLatticeBox
