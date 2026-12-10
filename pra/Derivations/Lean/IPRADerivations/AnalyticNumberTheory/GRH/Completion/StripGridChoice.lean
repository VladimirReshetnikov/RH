import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StripGridFinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StripGridColumns

/-!
# RH from the strip grid whose mesh is the mesh of the fine vertical margins

`StripGridFinal.rh_of_strip_grid` has, for each cutoff, the side conditions `40 ≤ Sg`, `1 ≤ D`
and `room` (`320·M^(c+1)·D ≤ m·Sg`) on the constants of the grid. If the grid is the mesh of
`FinePositionVertical.fine_real_vertical_margin` and its margin is the margin of that theorem,

    `Sg = choiceMesh t Gn = 2·t·(Gn+1)`,
    `D  = choiceDen D₀ Gr Gn U = D₀·(2·4^(Gr+1))·(2·4^(U·(Gn+1)))`,       `m = a`,
    `choiceBound M c D₀ Gr Gn U = 2048·(U·(M^(c+1)·(D₀·2·4^(Gr+1))·4^(U·(Gn+1)))) ≤ t`,

(`M = charCap 18480 J`, `c = count 18480`), these three follow
(`StripGridColumns.fine_room_of_choice`). The constants `a, D₀, Gr, Gn, t, U` are terms of the
outer context (terms in the variable of `unitContext` only): the start margin `a/D₀`, the bound
`Gr` of the real leg, the bound `Gn` of the vertical leg, the mesh parameter `t` and the height
`U` are the same for all feet and all stages.

## Results

* `choiceMesh`, `choiceDen`, `choiceBound`, `choice_conditions`.
* `rh_of_strip_grid_choice`: **`[] ⊢[PRAAx] RiemannIPRA.RH`** from the two grid schemas at every
  length term `L ≥ L₀` (for each of the cutoffs `n`, `2n`; `L₀` an arbitrary term, `L₀ = 0` for
  all `L`; the form of `StripGridFinal.rh_of_strip_grid_eventually`) with the constants of the
  mesh choice, and `1 ≤ a`, `1 ≤ D₀`, `1 ≤ U`, `choiceBound … ≤ t`, `hlo`, `hhi`.

Not proved here (explicit hypotheses): the grid schemas; `1 ≤ a`, `1 ≤ D₀`, `1 ≤ U`; the mesh
bound `choiceBound … ≤ t`; `hlo`; `hhi`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridChoice

open_ipra
open LeanProofs.IPRA.Analysis
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GeneratedExponentTables (count)
open RHEndpointUnit (cutoff unitContext)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (cap_positive)
open RHLevelTowerChain (towerLevel)
open CutTransferCloseEndpoint (gapDenominator)
open GridCoverSchema (gridMargin gridMarginMirror)
open RightHalfFloorLine (stripWidth)
open StripGridColumns (fine_room_of_choice choice_denominator_positive)
open StripGridFinal (rh_of_strip_grid_eventually)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The mesh denominator of the mesh choice: `2·t·(Gn+1)`. -/
abbrev choiceMesh (t Gn : PTm n) : PTm n := two*(t*succ Gn)

/-- The denominator of the margin of the mesh choice: `D₀·(2·4^(Gr+1))·(2·4^(U·(Gn+1)))`. -/
abbrev choiceDen (D0 Gr Gn U : PTm n) : PTm n :=
  D0*(two*pw two (two*succ Gr))*(two*pw two (two*(U*succ Gn)))

/-- The lower bound of the mesh parameter `t` in the fine format:
`2048·(U·(M^(c+1)·(D₀·2·4^(Gr+1))·4^(U·(Gn+1))))`. -/
abbrev choiceBound (M c D0 Gr Gn U : PTm n) : PTm n :=
  num 2048*(U*(pw M (succ c)*(D0*(two*pw two (two*succ Gr)))*pw two (two*(U*succ Gn))))

/-- **The side conditions of the covering for the mesh choice**: `40 ≤ Sg`, `1 ≤ D` and `room`
for `Sg = choiceMesh t Gn`, `D = choiceDen D₀ Gr Gn U`, `m = a`. -/
theorem choice_conditions (J a D0 Gr Gn t U : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hD0 : Γ ⊢[PRAAx] le one D0) (hU : Γ ⊢[PRAAx] le one U)
    (ht : Γ ⊢[PRAAx] le
      (choiceBound (charCap towerLevel J) (count towerLevel) D0 Gr Gn U) t) :
    Γ ⊢[PRAAx] (le (num 40) (choiceMesh t Gn) ⋏ le one (choiceDen D0 Gr Gn U)) ⋏
      le (two*((num 8*(num 10*charCap towerLevel J)*two)*
          (choiceDen D0 Gr Gn U * pw (charCap towerLevel J) (count towerLevel))))
        (a*choiceMesh t Gn) :=
  have r := fine_room_of_choice (charCap towerLevel J) (count towerLevel) D0 Gr Gn a
    (choiceMesh t Gn) t U (cap_positive towerLevel J) hD0 ha hU (.eqRefl _) ht
  .andI (.andI r.andE₂ (choice_denominator_positive D0 Gr Gn U hD0)) r.andE₁

/-- **`RiemannIPRA.RH` from margins on the strip grid that is the mesh of the fine vertical
margins.** For each cutoff `y ∈ {n, 2n}` (`J = reportJT 1 y`, `M = charCap 18480 J`): the grid
has the denominator `2·t·(Gn+1)`, the columns `lo..hi`, the rows up to `(J+2)·Sg`, and the margin
`a/(D₀·(2·4^(Gr+1))·(2·4^(U·(Gn+1))))`, at every length term `L ≥ L₀`; the mesh parameter satisfies
`2048·(U·(M^(c+1)·(D₀·2·4^(Gr+1))·4^(U·(Gn+1)))) ≤ t`. -/
theorem rh_of_strip_grid_choice
    (L0N κN loN hiN aN D0N GrN GnN tN UN L02 κ2 lo2 hi2 a2 D02 Gr2 Gn2 t2 U2 : PTm 1)
    -- the cutoff `n`
    (upperN : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L0N L) →
      (unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one cutoff) κN
        (reportSplitStage towerLevel (reportJT one cutoff) L) (choiceMesh tN GnN) loN hiN
        ((reportJT one cutoff+two)*choiceMesh tN GnN) aN (choiceDen D0N GrN GnN UN)))
    (mirrorN : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L0N L) →
      (unitContext ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one cutoff) κN
        (reportSplitStage towerLevel (reportJT one cutoff) L) (choiceMesh tN GnN) loN hiN
        ((reportJT one cutoff+two)*choiceMesh tN GnN) aN (choiceDen D0N GrN GnN UN)))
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
    (upper2 : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L02 L) →
      (unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one (two*cutoff)) κ2
        (reportSplitStage towerLevel (reportJT one (two*cutoff)) L) (choiceMesh t2 Gn2) lo2 hi2
        ((reportJT one (two*cutoff)+two)*choiceMesh t2 Gn2) a2 (choiceDen D02 Gr2 Gn2 U2)))
    (mirror2 : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L02 L) →
      (unitContext ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one (two*cutoff)) κ2
        (reportSplitStage towerLevel (reportJT one (two*cutoff)) L) (choiceMesh t2 Gn2) lo2 hi2
        ((reportJT one (two*cutoff)+two)*choiceMesh t2 Gn2) a2 (choiceDen D02 Gr2 Gn2 U2)))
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
  have cN := choice_conditions (reportJT one cutoff) aN D0N GrN GnN tN UN haN hD0N hUN htN
  have c2 := choice_conditions (reportJT one (two*cutoff)) a2 D02 Gr2 Gn2 t2 U2 ha2 hD02 hU2 ht2
  rh_of_strip_grid_eventually L0N κN (choiceMesh tN GnN) loN hiN aN (choiceDen D0N GrN GnN UN)
    L02 κ2 (choiceMesh t2 Gn2) lo2 hi2 a2 (choiceDen D02 Gr2 Gn2 U2)
    upperN mirrorN cN.andE₁.andE₁ cN.andE₁.andE₂ hloN hhiN cN.andE₂
    upper2 mirror2 c2.andE₁.andE₁ c2.andE₁.andE₂ hlo2 hhi2 c2.andE₂

#print axioms choice_conditions
#print axioms rh_of_strip_grid_choice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridChoice
