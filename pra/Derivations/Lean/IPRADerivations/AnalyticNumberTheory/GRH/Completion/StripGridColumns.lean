import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionVertical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverVertical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverCut

/-!
# The columns of the grid in the fine position format

`GridCoverVertical.real_vertical_column` states the conclusion of
`VerticalSegmentCut.real_vertical_margin` as a column schema `GridCoverSchema.columnLower`. That
theorem uses the position format in whole eighths and needs the hypothesis `room`
(`4·Nm² + d² + 2·d·S ≤ 4·d·S·anchor J`, `d = 2·a₁ − S`), which fails for the feet close to
`Re = 1/2`. `FinePositionVertical.fine_real_vertical_margin` has the same conclusion in the fine
format (positions over 16) with `room` replaced by `U² ≤ 127·(J+12)²`, valid for every foot with
`1/2 ≤ Re ≤ 4`. Here its conclusion, and that of its mirror version, are stated as columns.

## What differs from `GridCoverVertical` (the vertical leg only; the real leg is unchanged)

* `ht`: `2048·(U·(M^(count q + 1)·(D₀·2·4^(Gr+1))·4^(U·(Gn+1)))) ≤ t` (was `512·…`);
* `hUJ : U² ≤ 127·(J+12)²` in place of `room`;
* `hEkN : (count q + 1)·closeNum 16 q J B ≤ Ek` (was `closeNum 8`);
* the margin programs in the antecedent of `twoSidedSchema` carry `closeNum (num 16) q J B` and
  the cap denominator `num 16`.

The conclusion is unchanged: the margin `a(x)/(D₀(x)·2·4^(Gr(x)+1)·2·4^(U·(Gn(x)+1)))` on the
whole column of the foot `a₁(x)`.

## Results

* `fine_real_vertical_column`: the hypotheses of `fine_real_vertical_margin` other than `j ≤ Nm`
  give `columnLower P J(x) S(x) Nm a(x) (D₀(x)·2·4^(Gr(x)+1)·2·4^(U·(Gn(x)+1))) a₁(x)`.
* `fine_real_mirror_margin`: the mirror version of `fine_real_vertical_margin`
  (`RealSegmentCut.real_segment_margin_explicit` composed with
  `FinePositionVertical.fine_mirror_margin_of_real`; `FinePositionVertical` does not state it):
  the same margin at `mirrorPoint J S a₁ (j, x)`, with `twoSidedSchema` on the mirror mesh.
* `fine_real_mirror_column`: its conclusion as `columnLowerMirror`.
* `fine_room_of_choice` (**the order of choices in the fine format**): with the mesh choice of
  `fine_real_vertical_margin` (`S = 2·t·(Gn+1)`,
  `2048·U·(M^(c+1)·(D₀·2·4^(Gr+1))·4^(U(Gn+1))) ≤ t`) and its margin, the two size conditions
  of the covering of `GridCoverCut` / `StripGridFar` hold: `2·((8·(10·M)·2)·(D·M^c)) ≤ a·S`
  and `40 ≤ S`. The cover uses the caps of radius `1/10` (`FloorFromMarginCaps.wide_caps`,
  `Dc = 10`), not `FinePositionApart.fine_point_caps` (`Dc = 16`): the position
  `|x| ≤ anchor J − 19/40` of a grid point with `1/2 ≤ Re ≤ 4` is proved
  (`GridCoverNearest.nearest_position`) and the larger radius gives the weaker size conditions
  (`step`: `40 ≤ Sg` instead of `64 ≤ Sg`; `room` with the factor `10` instead of `16`). The fine
  format is needed for the PROPAGATION of the margin up the columns, not for the covering.
  Since `2048 ≥ 512`, the statement follows from `GridCoverCut.room_of_choice`.
* `choice_denominator_positive`: `1 ≤ D₀·2·4^(Gr+1)·2·4^(U(Gn+1))` from `1 ≤ D₀`.

The grid schema from the columns is `GridCoverVertical.grid_of_vertical_columns` (and its mirror
version) unchanged: it only uses the column schema.

Not proved here: every hypothesis of `fine_real_vertical_margin` and of
`fine_real_mirror_margin` (in particular the two `twoSidedSchema` and the real leg).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridColumns

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (subst_centeredVertex)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyCharacters (charCap subst_charCap)
open MarginFamilyCharacterMargin (characterTable cap_positive)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (closeNum positivitySchema)
open RealSegmentChoice (choice_factor_positive choice_mesh_positive)
open RealSegmentCut (real_segment_margin_explicit)
open VerticalSegmentMesh (vertPoint vert_point_at mirrorPoint mirror_point_at)
open VerticalSegmentSchema (twoSidedSchema)
open VerticalSegmentMargin (footDen)
open VerticalSegmentVertex (subst_mirrorVertex)
open FinePositionVertical (fine_real_vertical_margin fine_mirror_margin_of_real)
open GridCoverSchema (columnLower subst_characterTable columnLowerMirror)
open GridCoverCut (room_of_choice)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Above the axis -/

/-- **The margin on the whole column above one point of the real segment**: the conclusion of
`fine_real_vertical_margin` for all mesh indices `j ≤ Nm`, as the column schema. -/
theorem fine_real_vertical_column
    (q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1)
    (Nm0 x j0 t0 Nm t U d N Dn m : PTm n)
    -- common
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    -- the real leg
    (hj0 : Γ ⊢[PRAAx] le j0 Nm0)
    (hEkr : Γ ⊢[PRAAx] le one (inst1 Ekr x)) (hBr : Γ ⊢[PRAAx] le one (inst1 Br x))
    (eS0 : Γ ⊢[PRAAx] inst1 S0 x ≐ two*(t0*succ (inst1 Gr x)))
    (ht0 : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
        pw two (two*succ (inst1 Gr x)))) t0)
    (hNmS0 : Γ ⊢[PRAAx] le Nm0 (inst1 S0 x))
    (cut : Γ ⊢[PRAAx] le (inst1 S0 x+two*Nm0) (two*inst1 a0 x))
    (hr0 : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S0 x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) zero x)) (inst1 a x) (inst1 D0 x))
    (hEkr1 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 k x))))
    (hEkr2 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 kp x))))
    (hBfloor0 : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 Br x))
    (small0 : Γ ⊢[PRAAx] le (two*inst1 Br x) (inst1 Ekr x))
    (hEkN0 : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J Br) x)
      (inst1 Ekr x))
    (pos0 : Γ ⊢[PRAAx] positivitySchema (meshPoint J S0 a0)
      (closedNum a D0 (transferNum (succ (count q)) one S0 (closeNum (num 8) q J Br) Ekr Gr S0)
        (transferDen S0 Ekr S0) (num 8) one S0 (pw (charCap q J) (succ (count q))))
      (closedDen D0 (transferDen S0 Ekr S0) S0) q J k kp (radiusPoint one (inst1 S0 x))
      (inst1 Gr x) (inst1 S0 x) Nm0 x)
    -- the vertical leg
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] columnLower
      (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
      (inst1 J x) (inst1 S x) Nm (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x)))))
      (inst1 a1 x) := by
  unfold columnLower
  ipra_enter [hj] with [hq, hk, hsp, hD, ha, hj0, hEkr, hBr, eS0, ht0, hNmS0, cut, hr0, start,
    hEkr1, hEkr2, hBfloor0, small0, hEkN0, pos0, hEk, hB, hU, eS, ht, hNmS, ed, hr, hUJ, hm, eSm,
    ea, hEk1, hEk2, hBfloor, small, hEkN, hDn, hN, bounds]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count, subst_characterTable, subst_centeredVertex,
      subst_radiusPoint]
  have r := fine_real_vertical_margin q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 _ _ _ _ _
    (var 0) _ _ _ _ _ _ hq hk hsp hD ha hj0 hEkr hBr eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2
    hBfloor0 small0 hEkN0 pos0 hj hEk hB hU eS ht hNmS ed hr hUJ hm eSm ea hEk1 hEk2 hBfloor small hEkN hDn hN
    bounds
  rw [vert_point_at] at r
  exact r

/-! ### Below the axis -/

/-- **The margin of the product of all tables at the points below a point of the real segment**,
from the start margin on the real axis, the one-sided bound on the real mesh and the two-sided
bound on the mirror mesh. -/
theorem fine_real_mirror_margin
    (q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1)
    (Nm0 x j0 t0 Nm j t U d N Dn m : PTm n)
    -- common
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    -- the real leg
    (hj0 : Γ ⊢[PRAAx] le j0 Nm0)
    (hEkr : Γ ⊢[PRAAx] le one (inst1 Ekr x)) (hBr : Γ ⊢[PRAAx] le one (inst1 Br x))
    (eS0 : Γ ⊢[PRAAx] inst1 S0 x ≐ two*(t0*succ (inst1 Gr x)))
    (ht0 : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
        pw two (two*succ (inst1 Gr x)))) t0)
    (hNmS0 : Γ ⊢[PRAAx] le Nm0 (inst1 S0 x))
    (cut : Γ ⊢[PRAAx] le (inst1 S0 x+two*Nm0) (two*inst1 a0 x))
    (hr0 : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S0 x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) zero x)) (inst1 a x) (inst1 D0 x))
    (hEkr1 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 k x))))
    (hEkr2 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 kp x))))
    (hBfloor0 : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 Br x))
    (small0 : Γ ⊢[PRAAx] le (two*inst1 Br x) (inst1 Ekr x))
    (hEkN0 : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J Br) x)
      (inst1 Ekr x))
    (pos0 : Γ ⊢[PRAAx] positivitySchema (meshPoint J S0 a0)
      (closedNum a D0 (transferNum (succ (count q)) one S0 (closeNum (num 8) q J Br) Ekr Gr S0)
        (transferDen S0 Ekr S0) (num 8) one S0 (pw (charCap q J) (succ (count q))))
      (closedDen D0 (transferDen S0 Ekr S0) S0) q J k kp (radiusPoint one (inst1 S0 x))
      (inst1 Gr x) (inst1 S0 x) Nm0 x)
    -- the vertical leg
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) j x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x) :=
    choice_mesh_positive (inst1 Gr x) (inst1 S0 x) t0 eS0
      (choice_factor_positive _ t0
        (Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le (cap_positive _ _) _) hD)
          (by ipra_pos)) ht0)
  exact fine_mirror_margin_of_real q J k kp a D0 Gr Gn B Ek S a1 S0 a0 Nm x j t U d N Dn j0 m hj hq
    hk hsp hD hEk hB ha hU eS ht hNmS ed hr hUJ hS0 hm eSm ea
    (real_segment_margin_explicit q J k kp a D0 Gr Br Ekr S0 a0 Nm0 x j0 t0 hj0 hq hk hsp hD hEkr
      hBr ha eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0 hEkN0 pos0)
    hEk1 hEk2 hBfloor small hEkN hDn hN bounds

/-- **The margin on the whole column below one point of the real segment**: the conclusion of
`fine_real_mirror_margin` for all mesh indices `j ≤ Nm`, as the column schema. -/
theorem fine_real_mirror_column
    (q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1)
    (Nm0 x j0 t0 Nm t U d N Dn m : PTm n)
    -- common
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    -- the real leg
    (hj0 : Γ ⊢[PRAAx] le j0 Nm0)
    (hEkr : Γ ⊢[PRAAx] le one (inst1 Ekr x)) (hBr : Γ ⊢[PRAAx] le one (inst1 Br x))
    (eS0 : Γ ⊢[PRAAx] inst1 S0 x ≐ two*(t0*succ (inst1 Gr x)))
    (ht0 : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
        pw two (two*succ (inst1 Gr x)))) t0)
    (hNmS0 : Γ ⊢[PRAAx] le Nm0 (inst1 S0 x))
    (cut : Γ ⊢[PRAAx] le (inst1 S0 x+two*Nm0) (two*inst1 a0 x))
    (hr0 : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S0 x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) zero x)) (inst1 a x) (inst1 D0 x))
    (hEkr1 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 k x))))
    (hEkr2 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 kp x))))
    (hBfloor0 : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 Br x))
    (small0 : Γ ⊢[PRAAx] le (two*inst1 Br x) (inst1 Ekr x))
    (hEkN0 : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J Br) x)
      (inst1 Ekr x))
    (pos0 : Γ ⊢[PRAAx] positivitySchema (meshPoint J S0 a0)
      (closedNum a D0 (transferNum (succ (count q)) one S0 (closeNum (num 8) q J Br) Ekr Gr S0)
        (transferDen S0 Ekr S0) (num 8) one S0 (pw (charCap q J) (succ (count q))))
      (closedDen D0 (transferDen S0 Ekr S0) S0) q J k kp (radiusPoint one (inst1 S0 x))
      (inst1 Gr x) (inst1 S0 x) Nm0 x)
    -- the vertical leg
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (hUJ : Γ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
    (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
        (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] columnLowerMirror
      (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
      (inst1 J x) (inst1 S x) Nm (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x)))))
      (inst1 a1 x) := by
  unfold columnLowerMirror
  ipra_enter [hj] with [hq, hk, hsp, hD, ha, hj0, hEkr, hBr, eS0, ht0, hNmS0, cut, hr0, start,
    hEkr1, hEkr2, hBfloor0, small0, hEkN0, pos0, hEk, hB, hU, eS, ht, hNmS, ed, hr, hUJ, hm, eSm,
    ea, hEk1, hEk2, hBfloor, small, hEkN, hDn, hN, bounds]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count, subst_characterTable, subst_mirrorVertex,
      subst_radiusPoint]
  have r := fine_real_mirror_margin q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 _ _ _ _ _ (var 0) _ _
    _ _ _ _ hq hk hsp hD ha hj0 hEkr hBr eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0
    hEkN0 pos0 hj hEk hB hU eS ht hNmS ed hr hUJ hm eSm ea hEk1 hEk2 hBfloor small hEkN hDn hN
    bounds
  rw [mirror_point_at] at r
  exact r

/-! ### The order of choices -/

/-- **The mesh of the fine margins is fine enough to be the grid of the cover.** With the mesh
choice of `FinePositionVertical.fine_real_vertical_margin` (`S = 2·t·(Gn+1)`,
`2048·U·(M^(c+1)·(D₀·2·4^(Gr+1))·4^(U(Gn+1))) ≤ t`) and its margin
`a/(D₀·2·4^(Gr+1)·2·4^(U(Gn+1)))`, the two size conditions of the covering (caps of radius
`1/10`) hold: `2·((8·(10·M)·2)·(D·M^c)) ≤ a·S` and `40 ≤ S`. -/
theorem fine_room_of_choice (M c D0 Gr Gn a S t U : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hD0 : Γ ⊢[PRAAx] le one D0)
    (ha : Γ ⊢[PRAAx] le one a) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ Gn))
    (ht : Γ ⊢[PRAAx] le
      (num 2048*(U*(pw M (succ c)*(D0*(two*pw two (two*succ Gr)))*
        pw two (two*(U*succ Gn))))) t) :
    Γ ⊢[PRAAx] le
        (two*((num 8*(num 10*M)*two)*
          ((D0*(two*pw two (two*succ Gr))*(two*pw two (two*(U*succ Gn))))*pw M c)))
        (a*S) ⋏
      le (num 40) S :=
  room_of_choice M c D0 Gr Gn a S t U hM hD0 ha hU eS
    (le_trans
      (mul_le_mul_right
        (U*(pw M (succ c)*(D0*(two*pw two (two*succ Gr)))*pw two (two*(U*succ Gn))))
        (by ipra_le! : Γ ⊢[PRAAx] le (num 512) (num 2048)))
      ht)

/-- The denominator of the margin of the mesh choice is positive. -/
theorem choice_denominator_positive (D0 Gr Gn U : PTm n) (hD0 : Γ ⊢[PRAAx] le one D0) :
    Γ ⊢[PRAAx] le one (D0*(two*pw two (two*succ Gr))*(two*pw two (two*(U*succ Gn)))) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ hD0 (by ipra_pos)) (by ipra_pos)

#print axioms fine_real_vertical_column
#print axioms fine_real_mirror_margin
#print axioms fine_real_mirror_column
#print axioms fine_room_of_choice
#print axioms choice_denominator_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridColumns
