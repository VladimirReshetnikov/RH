import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverSchema

/-!
# The grid margin schema from the margins on vertical meshes

`VerticalSegmentCut.real_vertical_margin` concludes, for ONE foot and one mesh index `j ≤ Nm`
(terms of its context),

    `|P(vertPoint J S a₁ (j, x))| ≥ a(x)/(D₀(x)·2·4^(Gr(x)+1)·2·4^(U·(Gn(x)+1)))`,

where `vertPoint J S a₁ (j, x) = centeredVertex J(x) S(x) 0 a₁(x) j`, `P = characterTable q(x) J(x)
k(x) kp(x)`, and `q, J, k, kp, a, D₀, Gr, Gn, S, a₁` are programs of one datum `x`.

## Results

* `real_vertical_column` (**one column**): the hypotheses of `real_vertical_margin` other than
  `j ≤ Nm`, in a context `Γ`, give in `Γ`

      `columnLower P J(x) S(x) Nm a(x) (D₀(x)·2·4^(Gr(x)+1)·2·4^(U·(Gn(x)+1))) a₁(x)`,

  the margin on the whole column of the foot `a₁(x)`, as one formula. (The theorem is applied
  under the binder of `j`; every hypothesis is shifted there.)
* `grid_of_vertical_columns` (**the grid**; quantifier manipulation): let `X` be a term of the
  context of a column index `i = var 0` with `lo ≤ i ≤ hi` (the datum of the column, for instance
  `pairT (var 0) (Syn.shift x)`). If in that context the column schema of `real_vertical_column`
  holds at the datum `X` (i.e. ALL hypotheses of `real_vertical_margin` hold there at the datum
  `X`) and

      `P(X) ≐ P`,  `J(X) ≐ J`,  `S(X) ≐ S`,  `a₁(X) ≐ i`,  `Nm ≐ Nj`,
      `a(X) ≐ m`,  `D₀(X)·2·4^(Gr(X)+1)·2·4^(U·(Gn(X)+1)) ≐ D`

  with `P, J, S, Nj, m, D` terms of the outer context (shifted), then
  `gridLower P J S lo hi Nj m D` holds in the outer context.

## What must be uniform in the foot

The seven identifications above: the table (the level and the two stages), the chart level, the
mesh denominator `S` (the grid of all feet is ONE grid: `S = S₀·m` with the same `S` for every
foot; for every column of the grid to be a foot, `m = 1`, i.e. the real mesh has the denominator
of the vertical ones), the number of rows `Nm`, and the margin, i.e. the start margin `a/D₀`, the
real bound `Gr`, the vertical bound `Gn` and the height `U`. A margin that varies with the foot is
first brought to a common lower bound by `GridCoverSchema.column_weaken`.

Every other hypothesis of `real_vertical_margin` may depend on the foot through the datum `X`,
but must be DERIVED in the context of the column for every `lo ≤ i ≤ hi`: in particular
`twoSidedSchema` on the vertical mesh of the foot `i` with a bound `N/Dn ≤ Gn` (the constant `Gn`
uniform, `N`, `Dn` may depend on `i`), the `room` at the last row (it depends on the foot through
`d = 2·a₁ − S`, and is weakest for the leftmost column), `j₀ ≤ Nm₀` (the foot is a point of the
real mesh), and the real leg up to the foot.

## Below the axis

* `real_mirror_margin`: the composition of `RealSegmentCut.real_segment_margin_explicit` with
  `VerticalSegmentMargin.mirror_margin_of_real` (the mirror version of `real_vertical_margin`,
  which `VerticalSegmentCut` does not state): the same margin at
  `mirrorPoint J S a₁ (j, x) = mirrorVertex J(x) S(x) a₁(x) j`, with `twoSidedSchema` on the mirror
  mesh; all other hypotheses are literally those of `real_vertical_margin`.
* `real_mirror_column`, `grid_mirror_of_vertical_columns`: the same two reductions below the axis
  (`columnLowerMirror`, `gridLowerMirror`).

Not proved here: every hypothesis of `real_vertical_margin` and of `real_mirror_margin` (in
particular the two `twoSidedSchema`, the `room`, the real leg), and the seven identifications.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverVertical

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
open VerticalSegmentMargin (footDen mirror_margin_of_real)
open VerticalSegmentVertex (subst_mirrorVertex)
open VerticalSegmentCut (real_vertical_margin)
open GridCoverSchema (columnLower gridLower subst_characterTable column_congr grid_of_columns
  columnLowerMirror gridLowerMirror column_mirror_congr grid_mirror_of_columns)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The margin on the whole column above one point of the real segment**: the conclusion of
`real_vertical_margin` for all mesh indices `j ≤ Nm`, as the column schema. -/
theorem real_vertical_column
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
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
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
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] columnLower
      (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
      (inst1 J x) (inst1 S x) Nm (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x)))))
      (inst1 a1 x) := by
  unfold columnLower
  ipra_enter [hj] with [hq, hk, hsp, hD, ha, hj0, hEkr, hBr, eS0, ht0, hNmS0, cut, hr0, start,
    hEkr1, hEkr2, hBfloor0, small0, hEkN0, pos0, hEk, hB, hU, eS, ht, hNmS, ed, hr, room, hm, eSm,
    ea, hEk1, hEk2, hBfloor, small, hEkN, hDn, hN, bounds]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count, subst_characterTable, subst_centeredVertex,
      subst_radiusPoint]
  have r := real_vertical_margin q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 _ _ _ _ _ (var 0) _ _
    _ _ _ _ hq hk hsp hD ha hj0 hEkr hBr eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0
    hEkN0 pos0 hj hEk hB hU eS ht hNmS ed hr room hm eSm ea hEk1 hEk2 hBfloor small hEkN hDn hN
    bounds
  rw [vert_point_at] at r
  exact r

/-- **The grid schema from the column schemas of the feet.** `X` is the datum of the column
`i = var 0`; the seven identifications say which constants are uniform in the foot. -/
theorem grid_of_vertical_columns (q J k kp a S a1 : PTm 1) (P Jo So lo hi Nj mo Do : PTm n)
    (X Nm Den : PTm (n+1))
    (column : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      columnLower (characterTable (inst1 q X) (inst1 J X) (inst1 k X) (inst1 kp X))
        (inst1 J X) (inst1 S X) Nm (inst1 a X) Den (inst1 a1 X))
    (eP : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      characterTable (inst1 q X) (inst1 J X) (inst1 k X) (inst1 kp X) ≐ Syn.shift P)
    (eJ : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      inst1 J X ≐ Syn.shift Jo)
    (eS : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      inst1 S X ≐ Syn.shift So)
    (eN : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      Nm ≐ Syn.shift Nj)
    (em : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      inst1 a X ≐ Syn.shift mo)
    (eD : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      Den ≐ Syn.shift Do)
    (ei : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      inst1 a1 X ≐ var 0) :
    Γ ⊢[PRAAx] gridLower P Jo So lo hi Nj mo Do :=
  grid_of_columns (column_congr eP eJ eS eN em eD ei column)

/-! ### Below the axis -/

/-- **The margin of the product of all tables at the points below a point of the real segment**,
from the start margin on the real axis, the one-sided bound on the real mesh and the two-sided
bound on the mirror mesh. -/
theorem real_mirror_margin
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
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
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
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (mirrorPoint J S a1) j x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x) :=
    choice_mesh_positive (inst1 Gr x) (inst1 S0 x) t0 eS0
      (choice_factor_positive _ t0
        (Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le (cap_positive _ _) _) hD) (by ipra_pos)) ht0)
  exact mirror_margin_of_real q J k kp a D0 Gr Gn B Ek S a1 S0 a0 Nm x j t U d N Dn j0 m hj hq
    hk hsp hD hEk hB ha hU eS ht hNmS ed hr room hS0 hm eSm ea
    (real_segment_margin_explicit q J k kp a D0 Gr Br Ekr S0 a0 Nm0 x j0 t0 hj0 hq hk hsp hD hEkr
      hBr ha eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0 hEkN0 pos0)
    hEk1 hEk2 hBfloor small hEkN hDn hN bounds

/-- **The margin on the whole column below one point of the real segment**: the conclusion of
`real_mirror_margin` for all mesh indices `j ≤ Nm`, as the column schema. -/
theorem real_mirror_column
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
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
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
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] columnLowerMirror
      (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
      (inst1 J x) (inst1 S x) Nm (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x)))))
      (inst1 a1 x) := by
  unfold columnLowerMirror
  ipra_enter [hj] with [hq, hk, hsp, hD, ha, hj0, hEkr, hBr, eS0, ht0, hNmS0, cut, hr0, start,
    hEkr1, hEkr2, hBfloor0, small0, hEkN0, pos0, hEk, hB, hU, eS, ht, hNmS, ed, hr, room, hm, eSm,
    ea, hEk1, hEk2, hBfloor, small, hEkN, hDn, hN, bounds]
    using [subst_unit, subst_anchor, PrincipalTaylorSplit.subst_status, subst_charCap,
      GeneratedExponentTables.subst_count, subst_characterTable, subst_mirrorVertex,
      subst_radiusPoint]
  have r := real_mirror_margin q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 _ _ _ _ _ (var 0) _ _
    _ _ _ _ hq hk hsp hD ha hj0 hEkr hBr eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0
    hEkN0 pos0 hj hEk hB hU eS ht hNmS ed hr room hm eSm ea hEk1 hEk2 hBfloor small hEkN hDn hN
    bounds
  rw [mirror_point_at] at r
  exact r

/-- **The grid schema below the axis from the column schemas of the feet.** `X` is the datum of the column
`i = var 0`; the seven identifications say which constants are uniform in the foot. -/
theorem grid_mirror_of_vertical_columns (q J k kp a S a1 : PTm 1) (P Jo So lo hi Nj mo Do : PTm n)
    (X Nm Den : PTm (n+1))
    (column : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      columnLowerMirror (characterTable (inst1 q X) (inst1 J X) (inst1 k X) (inst1 kp X))
        (inst1 J X) (inst1 S X) Nm (inst1 a X) Den (inst1 a1 X))
    (eP : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      characterTable (inst1 q X) (inst1 J X) (inst1 k X) (inst1 kp X) ≐ Syn.shift P)
    (eJ : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      inst1 J X ≐ Syn.shift Jo)
    (eS : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      inst1 S X ≐ Syn.shift So)
    (eN : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      Nm ≐ Syn.shift Nj)
    (em : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      inst1 a X ≐ Syn.shift mo)
    (eD : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      Den ≐ Syn.shift Do)
    (ei : le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift ⊢[PRAAx]
      inst1 a1 X ≐ var 0) :
    Γ ⊢[PRAAx] gridLowerMirror P Jo So lo hi Nj mo Do :=
  grid_mirror_of_columns (column_mirror_congr eP eJ eS eN em eD ei column)

#print axioms real_vertical_column
#print axioms grid_of_vertical_columns
#print axioms real_mirror_margin
#print axioms real_mirror_column
#print axioms grid_mirror_of_vertical_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverVertical
