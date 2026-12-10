import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StripGridChoice

/-!
# RH from the hypotheses of the fine vertical margins at every foot of the strip grid

`StripGridFinal.rh_of_strip_grid_eventually` assumes the grid schemas `gridMargin`,
`gridMarginMirror`.
`StripGridColumns.fine_real_vertical_column` / `fine_real_mirror_column` derive ONE column from
the hypotheses of `FinePositionVertical.fine_real_vertical_margin` (and of its mirror version),
and `GridCoverVertical.grid_of_vertical_columns` assembles the grid from the columns when seven
constants are identified with terms of the outer context. Here the three are composed.

## The hypothesis schema `FineColumns Γ P Jo So lo hi Nj mo Do`

Its fields live in the context of a column index, `columnContext Γ lo hi`
(`i = var 0`, `lo ≤ i ≤ hi`, over `Γ` shifted):

* the programs `q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1` of one datum and the terms
  `x` (the datum of the column), `Nm0 j0 t0` (real leg), `Nm t U d m` (vertical leg), `N Dn`
  (the bound of `twoSidedSchema` above the axis), `N' Dn'` (below the axis) of the column
  context;
* every hypothesis of `fine_real_vertical_margin` other than `j ≤ Nm`, literally, with the same
  names (`hq … bounds`), in the column context;
* `hDn'`, `hN'`, `boundsMirror`: the three hypotheses of the mirror version that differ
  (`twoSidedSchema` on `mirrorPoint J S a1`); all others are shared with the upper column;
* the seven identifications with the terms `P Jo So Nj mo Do` of the outer context and with the
  column index:

      `idP : characterTable q(x) J(x) k(x) kp(x) ≐ P`,     `idJ : J(x) ≐ Jo`,
      `idS : S(x) ≐ So`,     `idN : Nm ≐ Nj`,     `idm : a(x) ≐ mo`,
      `idD : D0(x)·(2·4^(Gr(x)+1))·(2·4^(U·(Gn(x)+1))) ≐ Do`,     `idi : a1(x) ≐ i`

  (the outer terms shifted under the binder of `i`).

## Results

* `grid_of_fine_columns`: `FineColumns Γ P Jo So lo hi Nj mo Do` gives
  `gridLower P Jo So lo hi Nj mo Do ⋏ gridLowerMirror P Jo So lo hi Nj mo Do` in `Γ`.
* `rh_of_strip_columns`: **`[] ⊢[PRAAx] RiemannIPRA.RH`** from `FineColumns` at every length
  term `L ≥ L₀` (for each of the cutoffs `n`, `2n`; `L₀` an arbitrary term, `L₀ = 0` for all `L`;
  `P` is the product table at the principal stage `reportSplitStage 18480 J L`) and the side
  conditions `hSg`, `hD`, `hlo`, `hhi`, `room` of `StripGridFinal.rh_of_strip_grid_eventually`.
* `rh_of_strip_columns_choice`: the same on top of `StripGridChoice.rh_of_strip_grid_choice`:
  the outer constants have the shape of the mesh choice (`So = 2·t·(Gn+1)`,
  `Do = D₀·(2·4^(Gr+1))·(2·4^(U·(Gn+1)))`), and the side conditions are `1 ≤ a`, `1 ≤ D₀`,
  `1 ≤ U`, the mesh bound, `hlo`, `hhi`.

Not proved here: every field of `FineColumns` (the analytic input and the seven identifications
at every foot and every length term), and the side conditions listed. The outer constants
`κ, Sg, lo, hi, m, D` do not depend on the length term `L`; the fields of `FineColumns` (programs
and terms included) may.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridFeet

open_ipra
open LeanProofs.IPRA.Analysis
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (closeNum positivitySchema)
open VerticalSegmentMesh (vertPoint mirrorPoint)
open VerticalSegmentSchema (twoSidedSchema)
open VerticalSegmentMargin (footDen)
open RHEndpointUnit (cutoff unitContext)
open RHLevelTowerChain (towerLevel)
open CutTransferCloseEndpoint (gapDenominator)
open GridCoverSchema (gridLower gridLowerMirror gridMargin gridMarginMirror)
open GridCoverVertical (grid_of_vertical_columns grid_mirror_of_vertical_columns)
open RightHalfFloorLine (stripWidth)
open StripGridColumns (fine_real_vertical_column fine_real_mirror_column)
open StripGridFinal (rh_of_strip_grid_eventually)
open StripGridChoice (choiceMesh choiceDen choiceBound rh_of_strip_grid_choice)
open scoped Fm

/-- The context of a column index `i = var 0` with `lo ≤ i ≤ hi`, over `Γ`. -/
abbrev columnContext {n : ℕ} (Γ : List (Fm PTm n)) (lo hi : PTm n) : List (Fm PTm (n+1)) :=
  le (var 0) (Syn.shift hi) :: le (Syn.shift lo) (var 0) :: Γ.map Fm.shift

section Columns

variable {n : ℕ} (Γ : List (Fm PTm n)) (P Jo So lo hi Nj mo Do : PTm n)

local notation "Δ" => columnContext Γ lo hi

/-- **The hypotheses of the fine vertical margins at every foot `lo ≤ i ≤ hi`, above and below
the axis, with the identifications of the constants that are uniform in the foot (hypothesis
schema).** The fields `hq … bounds` are the hypotheses of
`FinePositionVertical.fine_real_vertical_margin` other than `j ≤ Nm`, in the context of the
column index. -/
structure FineColumns where
  -- the programs of the datum
  (q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1)
  -- the terms of the column context
  (x Nm0 j0 t0 Nm t U d N Dn N' Dn' m : PTm (n+1))
  -- common
  (hq : Δ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
  (hk : Δ ⊢[PRAAx] le (num 550) (inst1 k x))
  (hsp : Δ ⊢[PRAAx]
    PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
  (hD : Δ ⊢[PRAAx] le one (inst1 D0 x))
  (ha : Δ ⊢[PRAAx] le one (inst1 a x))
  -- the real leg
  (hj0 : Δ ⊢[PRAAx] le j0 Nm0)
  (hEkr : Δ ⊢[PRAAx] le one (inst1 Ekr x))
  (hBr : Δ ⊢[PRAAx] le one (inst1 Br x))
  (eS0 : Δ ⊢[PRAAx] inst1 S0 x ≐ two*(t0*succ (inst1 Gr x)))
  (ht0 : Δ ⊢[PRAAx] le
    (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
      pw two (two*succ (inst1 Gr x)))) t0)
  (hNmS0 : Δ ⊢[PRAAx] le Nm0 (inst1 S0 x))
  (cut : Δ ⊢[PRAAx] le (inst1 S0 x+two*Nm0) (two*inst1 a0 x))
  (hr0 : Δ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S0 x))
  (start : Δ ⊢[PRAAx] lower
    (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
      (inst2 (meshPoint J S0 a0) zero x)) (inst1 a x) (inst1 D0 x))
  (hEkr1 : Δ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 k x))))
  (hEkr2 : Δ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 kp x))))
  (hBfloor0 : Δ ⊢[PRAAx] le
    (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
      pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
    (inst1 Br x))
  (small0 : Δ ⊢[PRAAx] le (two*inst1 Br x) (inst1 Ekr x))
  (hEkN0 : Δ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J Br) x)
    (inst1 Ekr x))
  (pos0 : Δ ⊢[PRAAx] positivitySchema (meshPoint J S0 a0)
    (closedNum a D0 (transferNum (succ (count q)) one S0 (closeNum (num 8) q J Br) Ekr Gr S0)
      (transferDen S0 Ekr S0) (num 8) one S0 (pw (charCap q J) (succ (count q))))
    (closedDen D0 (transferDen S0 Ekr S0) S0) q J k kp (radiusPoint one (inst1 S0 x))
    (inst1 Gr x) (inst1 S0 x) Nm0 x)
  -- the vertical leg
  (hEk : Δ ⊢[PRAAx] le one (inst1 Ek x))
  (hB : Δ ⊢[PRAAx] le one (inst1 B x))
  (hU : Δ ⊢[PRAAx] le one U)
  (eS : Δ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
  (ht : Δ ⊢[PRAAx] le
    (num 2048*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
      pw two (two*(U*succ (inst1 Gn x)))))) t)
  (hNmS : Δ ⊢[PRAAx] le Nm (U*inst1 S x))
  (ed : Δ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
  (hr : Δ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
  (hUJ : Δ ⊢[PRAAx] le (U*U) (num 127*((inst1 J x+num 12)*(inst1 J x+num 12))))
  (hm : Δ ⊢[PRAAx] le one m)
  (eSm : Δ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
  (ea : Δ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
  (hEk1 : Δ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
  (hEk2 : Δ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
  (hBfloor : Δ ⊢[PRAAx] le
    (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
      (two*pw two (two*(U*succ (inst1 Gn x))))*
      pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
    (inst1 B x))
  (small : Δ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
  (hEkN : Δ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 16) q J B) x)
    (inst1 Ek x))
  (hDn : Δ ⊢[PRAAx] le one Dn)
  (hN : Δ ⊢[PRAAx] le N (inst1 Gn x*Dn))
  (bounds : Δ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
    (closedNum a (footDen D0 Gr)
      (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
      (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
    (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x)
  -- below the axis
  (hDn' : Δ ⊢[PRAAx] le one Dn')
  (hN' : Δ ⊢[PRAAx] le N' (inst1 Gn x*Dn'))
  (boundsMirror : Δ ⊢[PRAAx] twoSidedSchema (mirrorPoint J S a1)
    (closedNum a (footDen D0 Gr)
      (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
      (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q))))
    (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N' Dn' Nm x)
  -- the identifications
  (idP : Δ ⊢[PRAAx]
    characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) ≐ Syn.shift P)
  (idJ : Δ ⊢[PRAAx] inst1 J x ≐ Syn.shift Jo)
  (idS : Δ ⊢[PRAAx] inst1 S x ≐ Syn.shift So)
  (idN : Δ ⊢[PRAAx] Nm ≐ Syn.shift Nj)
  (idm : Δ ⊢[PRAAx] inst1 a x ≐ Syn.shift mo)
  (idD : Δ ⊢[PRAAx]
    inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*(two*pw two (two*(U*succ (inst1 Gn x)))) ≐
      Syn.shift Do)
  (idi : Δ ⊢[PRAAx] inst1 a1 x ≐ var 0)

variable {Γ P Jo So lo hi Nj mo Do}

/-- **The two grid schemas from the hypotheses of the fine vertical margins at every foot.** -/
theorem grid_of_fine_columns (c : FineColumns Γ P Jo So lo hi Nj mo Do) :
    Γ ⊢[PRAAx] gridLower P Jo So lo hi Nj mo Do ⋏ gridLowerMirror P Jo So lo hi Nj mo Do :=
  .andI
    (grid_of_vertical_columns c.q c.J c.k c.kp c.a c.S c.a1 P Jo So lo hi Nj mo Do c.x c.Nm _
      (fine_real_vertical_column c.q c.J c.k c.kp c.a c.D0 c.Gr c.Br c.Ekr c.S0 c.a0 c.Gn c.B
        c.Ek c.S c.a1 c.Nm0 c.x c.j0 c.t0 c.Nm c.t c.U c.d c.N c.Dn c.m c.hq c.hk c.hsp c.hD
        c.ha c.hj0 c.hEkr c.hBr c.eS0 c.ht0 c.hNmS0 c.cut c.hr0 c.start c.hEkr1 c.hEkr2
        c.hBfloor0 c.small0 c.hEkN0 c.pos0 c.hEk c.hB c.hU c.eS c.ht c.hNmS c.ed c.hr c.hUJ
        c.hm c.eSm c.ea c.hEk1 c.hEk2 c.hBfloor c.small c.hEkN c.hDn c.hN c.bounds)
      c.idP c.idJ c.idS c.idN c.idm c.idD c.idi)
    (grid_mirror_of_vertical_columns c.q c.J c.k c.kp c.a c.S c.a1 P Jo So lo hi Nj mo Do c.x
      c.Nm _
      (fine_real_mirror_column c.q c.J c.k c.kp c.a c.D0 c.Gr c.Br c.Ekr c.S0 c.a0 c.Gn c.B
        c.Ek c.S c.a1 c.Nm0 c.x c.j0 c.t0 c.Nm c.t c.U c.d c.N' c.Dn' c.m c.hq c.hk c.hsp c.hD
        c.ha c.hj0 c.hEkr c.hBr c.eS0 c.ht0 c.hNmS0 c.cut c.hr0 c.start c.hEkr1 c.hEkr2
        c.hBfloor0 c.small0 c.hEkN0 c.pos0 c.hEk c.hB c.hU c.eS c.ht c.hNmS c.ed c.hr c.hUJ
        c.hm c.eSm c.ea c.hEk1 c.hEk2 c.hBfloor c.small c.hEkN c.hDn' c.hN' c.boundsMirror)
      c.idP c.idJ c.idS c.idN c.idm c.idD c.idi)

end Columns

/-! ### RH -/

/-- **`RiemannIPRA.RH` from the hypotheses of the fine vertical margins at every foot of the
strip grid and every length term.** For each cutoff `y ∈ {n, 2n}` (`J = reportJT 1 y`): the grid
has the denominator `Sg`, the columns `lo..hi`, the rows up to `(J+2)·Sg` and the margin `m/D`;
`FineColumns` is given for the product table at the principal stage of every length term
`L ≥ L₀`. -/
theorem rh_of_strip_columns (L0N κN SgN loN hiN mN DN L02 κ2 Sg2 lo2 hi2 m2 D2 : PTm 1)
    -- the cutoff `n`
    (columnsN : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L0N L) → FineColumns unitContext
      (characterTable towerLevel (reportJT one cutoff) κN
        (reportSplitStage towerLevel (reportJT one cutoff) L))
      (reportJT one cutoff) SgN loN hiN ((reportJT one cutoff+two)*SgN) mN DN)
    (hSgN : unitContext ⊢[PRAAx] le (num 40) SgN) (hDN : unitContext ⊢[PRAAx] le one DN)
    (hloN : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*loN+num 15*SgN))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*SgN)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhiN : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*SgN)
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*hiN+SgN))
    (roomN : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one cutoff))*two)*
        (DN * pw (charCap towerLevel (reportJT one cutoff)) (count towerLevel)))) (mN*SgN))
    -- the cutoff `2n`
    (columns2 : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L02 L) → FineColumns unitContext
      (characterTable towerLevel (reportJT one (two*cutoff)) κ2
        (reportSplitStage towerLevel (reportJT one (two*cutoff)) L))
      (reportJT one (two*cutoff)) Sg2 lo2 hi2 ((reportJT one (two*cutoff)+two)*Sg2) m2 D2)
    (hSg2 : unitContext ⊢[PRAAx] le (num 40) Sg2) (hD2 : unitContext ⊢[PRAAx] le one D2)
    (hlo2 : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*lo2+num 15*Sg2))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*Sg2)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhi2 : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*Sg2)
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*hi2+Sg2))
    (room2 : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one (two*cutoff)))*two)*
        (D2 * pw (charCap towerLevel (reportJT one (two*cutoff))) (count towerLevel))))
      (m2*Sg2)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_strip_grid_eventually L0N κN SgN loN hiN mN DN L02 κ2 Sg2 lo2 hi2 m2 D2
    (fun L h => (grid_of_fine_columns (columnsN L h)).andE₁)
    (fun L h => (grid_of_fine_columns (columnsN L h)).andE₂) hSgN hDN hloN hhiN roomN
    (fun L h => (grid_of_fine_columns (columns2 L h)).andE₁)
    (fun L h => (grid_of_fine_columns (columns2 L h)).andE₂) hSg2 hD2 hlo2 hhi2 room2

/-- **The same for the grid that is the mesh of the fine vertical margins**: the outer constants
are `Sg = 2·t·(Gn+1)`, `m = a`, `D = D₀·(2·4^(Gr+1))·(2·4^(U·(Gn+1)))` with terms
`a, D₀, Gr, Gn, t, U` of the outer context; `40 ≤ Sg`, `1 ≤ D` and `room` are derived. -/
theorem rh_of_strip_columns_choice
    (L0N κN loN hiN aN D0N GrN GnN tN UN L02 κ2 lo2 hi2 a2 D02 Gr2 Gn2 t2 U2 : PTm 1)
    -- the cutoff `n`
    (columnsN : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L0N L) → FineColumns unitContext
      (characterTable towerLevel (reportJT one cutoff) κN
        (reportSplitStage towerLevel (reportJT one cutoff) L))
      (reportJT one cutoff) (choiceMesh tN GnN) loN hiN
      ((reportJT one cutoff+two)*choiceMesh tN GnN) aN (choiceDen D0N GrN GnN UN))
    (haN : unitContext ⊢[PRAAx] le one aN) (hD0N : unitContext ⊢[PRAAx] le one D0N)
    (hUN : unitContext ⊢[PRAAx] le one UN)
    (htN : unitContext ⊢[PRAAx] le
      (choiceBound (charCap towerLevel (reportJT one cutoff)) (count towerLevel) D0N GrN GnN UN)
      tN)
    (hloN : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*
        (gapDenominator (reportLT cutoff)*loN+num 15*choiceMesh tN GnN))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*choiceMesh tN GnN)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhiN : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*choiceMesh tN GnN)
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*hiN+choiceMesh tN GnN))
    -- the cutoff `2n`
    (columns2 : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L02 L) → FineColumns unitContext
      (characterTable towerLevel (reportJT one (two*cutoff)) κ2
        (reportSplitStage towerLevel (reportJT one (two*cutoff)) L))
      (reportJT one (two*cutoff)) (choiceMesh t2 Gn2) lo2 hi2
      ((reportJT one (two*cutoff)+two)*choiceMesh t2 Gn2) a2 (choiceDen D02 Gr2 Gn2 U2))
    (ha2 : unitContext ⊢[PRAAx] le one a2) (hD02 : unitContext ⊢[PRAAx] le one D02)
    (hU2 : unitContext ⊢[PRAAx] le one U2)
    (ht2 : unitContext ⊢[PRAAx] le
      (choiceBound (charCap towerLevel (reportJT one (two*cutoff))) (count towerLevel) D02 Gr2
        Gn2 U2) t2)
    (hlo2 : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*
        (gapDenominator (reportLT cutoff)*lo2+num 15*choiceMesh t2 Gn2))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*choiceMesh t2 Gn2)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhi2 : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*
        choiceMesh t2 Gn2)
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*hi2+
        choiceMesh t2 Gn2)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_strip_grid_choice L0N κN loN hiN aN D0N GrN GnN tN UN L02 κ2 lo2 hi2 a2 D02 Gr2 Gn2
    t2 U2
    (fun L h => (grid_of_fine_columns (columnsN L h)).andE₁)
    (fun L h => (grid_of_fine_columns (columnsN L h)).andE₂) haN hD0N hUN htN hloN hhiN
    (fun L h => (grid_of_fine_columns (columns2 L h)).andE₁)
    (fun L h => (grid_of_fine_columns (columns2 L h)).andE₂) ha2 hD02 hU2 ht2 hlo2 hhi2

#print axioms grid_of_fine_columns
#print axioms rh_of_strip_columns
#print axioms rh_of_strip_columns_choice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridFeet
