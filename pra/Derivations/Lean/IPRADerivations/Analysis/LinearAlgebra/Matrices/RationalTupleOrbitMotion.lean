import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleOrbitTable

/-! # Motion of a tuple orbit column

Acting on the value x⁻¹ i y by (a,b) gives (xa)⁻¹ i (yb).
In particular right multiplication by h followed by conjugation
by g takes column (x,y) to column (xg,yhg). -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total total_pos move move_lt move_congr move_assoc move_units undo_move move_cancel
    relative_left motion motion_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i x y a b h g : PTm n}

theorem move_right_cancel (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt x (total p d f)) (hy : Γ ⊢[PRAAx] lt y (total p d f))
    (hg : Γ ⊢[PRAAx] lt g (total p d f))
    (eq : Γ ⊢[PRAAx] move false p d f x g ≐ move false p d f y g) :
    Γ ⊢[PRAAx] x ≐ y := by
  have back {j : PTm n} (hj : Γ ⊢[PRAAx] lt j (total p d f)) :
      Γ ⊢[PRAAx] move false p d f (move false p d f j g) (move true p d f g zero) ≐ j :=
    (move_assoc hp hj hg (move_lt true hp hg (total_pos d f hp))).eqTrans
      ((move_congr false p d f (.eqRefl j) (undo_move true hp hg (total_pos d f hp))).eqTrans
        (move_units hp hj).andE₂)
  exact (back hx).eqSymm.eqTrans ((move_congr false p d f eq (.eqRefl _)).eqTrans (back hy))

theorem orbit_motion_read (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (total p d f))
    (hx : Γ ⊢[PRAAx] lt x (total p d f)) (hy : Γ ⊢[PRAAx] lt y (total p d f)) :
    Γ ⊢[PRAAx] move false p d f x (motion p d f i x y) ≐ move false p d f i y := by
  have e := (relative_left hp hi (move_lt true hp hi hx) hy).eqSymm.eqTrans
    (move_congr true p d f (undo_move true hp hi hx) (.eqRefl _))
  exact (move_congr false p d f (.eqRefl x) e).eqTrans
    (undo_move true hp hx (move_lt false hp hi hy))

theorem orbit_motion_product (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (total p d f))
    (hx : Γ ⊢[PRAAx] lt x (total p d f)) (hy : Γ ⊢[PRAAx] lt y (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    Γ ⊢[PRAAx] motion p d f (motion p d f i x y) a b ≐
      motion p d f i (move false p d f x a) (move false p d f y b) := by
  have hxa := move_lt false hp hx ha
  have hyb := move_lt false hp hy hb
  have t := motion_lt hp hi hx hy
  have u := motion_lt hp t ha hb
  apply move_cancel hp hxa u (motion_lt hp hi hxa hyb)
  refine (move_assoc hp hx ha u).eqTrans ?_
  refine (move_congr false p d f (.eqRefl _) (orbit_motion_read hp t ha hb)).eqTrans ?_
  refine (move_assoc hp hx t hb).eqSymm.eqTrans ?_
  refine (move_congr false p d f (orbit_motion_read hp hi hx hy) (.eqRefl _)).eqTrans ?_
  exact (move_assoc hp hi hy hb).eqTrans (orbit_motion_read hp hi hxa hyb).eqSymm

theorem orbit_motion_right (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (total p d f))
    (hx : Γ ⊢[PRAAx] lt x (total p d f)) (hy : Γ ⊢[PRAAx] lt y (total p d f))
    (hh : Γ ⊢[PRAAx] lt h (total p d f)) :
    Γ ⊢[PRAAx] move false p d f (motion p d f i x y) h ≐
      motion p d f i x (move false p d f y h) := by
  have m := motion_lt hp hi hx hy
  have yh := move_lt false hp hy hh
  apply move_cancel hp hx (move_lt false hp m hh) (motion_lt hp hi hx yh)
  refine (move_assoc hp hx m hh).eqSymm.eqTrans ?_
  refine (move_congr false p d f (orbit_motion_read hp hi hx hy) (.eqRefl h)).eqTrans ?_
  exact (move_assoc hp hi hy hh).eqTrans (orbit_motion_read hp hi hx yh).eqSymm

theorem orbit_motion_shift (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (total p d f))
    (hx : Γ ⊢[PRAAx] lt x (total p d f)) (hy : Γ ⊢[PRAAx] lt y (total p d f))
    (hh : Γ ⊢[PRAAx] lt h (total p d f)) (hg : Γ ⊢[PRAAx] lt g (total p d f)) :
    let mul := move false p d f
    let act := motion p d f
    Γ ⊢[PRAAx] act (mul (act i x y) h) g g ≐ act i (mul x g) (mul (mul y h) g) := by
  intro mul act
  have e := orbit_motion_right hp hi hx hy hh
  have k := move_congr true p d f e (.eqRefl g)
  exact (move_congr true p d f k (.eqRefl g)).eqTrans
    (orbit_motion_product hp hi hx (move_lt false hp hy hh) hg hg)

#print axioms orbit_motion_right
#print axioms move_right_cancel
#print axioms orbit_motion_read
#print axioms orbit_motion_product
#print axioms orbit_motion_shift

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
