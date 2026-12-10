import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginCaps

/-!
# A root of the split of the modulus one at a high stage against a margin at the level 18480

Notation. `L ≥ 8` is an arbitrary length term, `J` a chart level, `A = anchor J`,
`k = reportSplitStage 1 J L`, `k_1 = prescribedStage 1 J L = k + 1`, `ρ = R_i` a listed root of the
principal split of the modulus one at the stage `k`. `Q = towerLevel = 18480`,
`kp = reportSplitStage Q J L` (the stage of the principal table of the level `Q` for the same `L`),
`P = characterTable Q J κ kp` the product table of the characters modulo `Q` (`κ` an arbitrary
stage of the nonprincipal tables), `M = charCap Q J`, `D′ = D·M^(count Q)`, `C = costCap Q J`.

The chain at the root:

    `|T^{(1)}_k(ρ)| ≤ 1/2^(2(k+1))`                 (`CutTransferPoint.principal_root_residual`)
    `|T^{(Q)}_{kp}(ρ)| ≤ 4779·C/2^(k_1)`            (`HighStageRootsSmall.root_small_tower`)
    `|T^{(Q)}_{kp}(ρ)| ≥ m/(2·D′)`                  (`FloorFromMarginFactor.principal_factor_near`)

from a margin `|P(x)| ≥ m/D` at a canonical point `x` with `|ρ − x| ≤ e/F`.

## Results

* `mesh_root_absurd`: a listed root `ρ` with the three bounds of `HighStageRootsRegion`
  (`|ρ| ≤ A − 1/4`, `Re s ≥ 1/2`, `|s| ≤ A`), a canonical point `x` with `|ρ − x| ≤ e/F`,
  `2·Dc·e ≤ F`, the caps of all tables about `x`, the margin `|P(x)| ≥ m/D` and the two size
  conditions

      `2·(8·Dc·M·e)·D′ ≤ m·F`                   (`room`: the mesh is fine; no stage)
      `4779·C·(2·D′) < m·2^(k_1)`               (`size`: the stage is high)

  derive every formula.
* `mesh_root_absurd_length`: the same with `size` replaced by `4779·C·(2·D′) ≤ m·L`
  (`HighStageRootsSmall.size_of_length`): a lower bound on the length term.
* `mesh_root_absurd_wide`: the same with the caps derived from the position
  `|x| ≤ A − 19/40` of the mesh point (`FloorFromMarginCaps.wide_caps`, `Dc = 10`).
* `direct_root_absurd`: a listed root `ρ` (any level `q ≥ 1`) with `|ρ| ≤ A` at which the table of
  its own stage has `|T^{(q)}_k(ρ)| ≥ m/D`, `D < m·2^(2(k+1))`, derives every formula (for a
  region with a direct lower bound of the principal table, no level change).

In `room` and in the caps no stage occurs; `C`, `M`, `count Q` are terms in `J` only. The stage
enters through `size` only, as a lower bound, PROVIDED the margin `m/D` supplied at the stage `kp`
does not itself deteriorate with `L` (the margin is a hypothesis here).

Not proved here (explicit hypotheses): the margin of the product at `x`; the caps about `x`
(derived in `mesh_root_absurd_wide` from the position of `x`); the three bounds on the root
(`HighStageRootsRegion.enlarged_point_bounds` derives them in the region of the cut); the two
size conditions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (canonical evaluate qadd)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GeneratedExponentTables (count)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedPrincipalLeftBinMark (principalRoots)
open ContourCountContradiction (lower_bounded_absurd)
open RealSignPositive (bounded_lower_absurd)
open FarRightSums (ordinals)
open MarginFamilyCap (capBlocks)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyCharacterMargin (characterTable)
open RHLevelTowerBudget (costCap cost_cap_positive)
open RHLevelTowerChain (towerLevel tower_positive)
open FloorFromMarginFactor (principal_factor_near factor_denominator_positive)
open FloorFromMarginCaps (wide_caps)
open CutTransferPoint (principal_root_residual)
open HighStageRootsSmall (root_small_tower size_of_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Root

variable (J L i : PTm n)

/-- **A root of the split of the modulus one at the stage of `L`, near a point where the product
of the character tables modulo 18480 has a margin, is contradictory** when the mesh is fine
(`room`) and the stage is high (`size`). -/
theorem mesh_root_absurd (κ x Dc m D e F : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))))
    (hrad : Γ ⊢[PRAAx] bounded
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)
      (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le
      (rawDen (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i))
      (two*realNumerator (anchor J)
        (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J)
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)) qone)
      (anchor J) one)
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (near : Γ ⊢[PRAAx] distanceBounded
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i) x e F)
    (step : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel J κ (reportSplitStage towerLevel J L)) (succ (count towerLevel))
      x one Dc (charCap towerLevel J))
    (margin : Γ ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel J κ (reportSplitStage towerLevel J L)) x) m D)
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(Dc*charCap towerLevel J)*e)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*F))
    (size : Γ ⊢[PRAAx] lt
      ((num 4779*costCap towerLevel J)*(two*(D * pw (charCap towerLevel J) (count towerLevel))))
      (m*unit (prescribedStage one J L))) :
    Γ ⊢[PRAAx] φ := by
  let ρ := entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i
  have hc : Γ ⊢[PRAAx] canonical ρ :=
    canonical_coefficient_at (principalRoots one J L) i
      (principal_roots_canonical one J L (le_refl one) hL) hi
  have low := principal_factor_near towerLevel J κ (reportSplitStage towerLevel J L) x ρ Dc m D e F
    hx hc hDc hD he hF near step caps margin room
  have small := root_small_tower J L i hL hi hrad hhalf hs
  exact bounded_lower_absurd _ (num 4779*costCap towerLevel J) (unit (prescribedStage one J L)) m
    (two*(D * pw (charCap towerLevel J) (count towerLevel))) φ (unit_positive _)
    (Common.one_le_mul _ _ Common.one_le_two (factor_denominator_positive towerLevel J D hD))
    small low size

/-- **The same with the stage condition as a lower bound on the length term**:
`4779·C·(2·D′) ≤ m·L`. -/
theorem mesh_root_absurd_length (κ x Dc m D e F : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))))
    (hrad : Γ ⊢[PRAAx] bounded
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)
      (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le
      (rawDen (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i))
      (two*realNumerator (anchor J)
        (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J)
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)) qone)
      (anchor J) one)
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (near : Γ ⊢[PRAAx] distanceBounded
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i) x e F)
    (step : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel J κ (reportSplitStage towerLevel J L)) (succ (count towerLevel))
      x one Dc (charCap towerLevel J))
    (margin : Γ ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel J κ (reportSplitStage towerLevel J L)) x) m D)
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(Dc*charCap towerLevel J)*e)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*F))
    (size : Γ ⊢[PRAAx] le
      ((num 4779*costCap towerLevel J)*(two*(D * pw (charCap towerLevel J) (count towerLevel))))
      (m*L)) :
    Γ ⊢[PRAAx] φ :=
  mesh_root_absurd J L i κ x Dc m D e F φ hL hi hrad hhalf hs hx hDc hD he hF near step caps
    margin room
    (size_of_length J L _ m
      (Common.one_le_mul _ _
        (Common.one_le_mul _ _ (Common.one_le_succ (num 4778))
          (cost_cap_positive towerLevel J tower_positive))
        (Common.one_le_mul _ _ Common.one_le_two (factor_denominator_positive towerLevel J D hD)))
      size)

/-- **The same with the caps derived from the position of the mesh point**:
`|x| ≤ A − 19/40`, radius of the caps `1/10`. -/
theorem mesh_root_absurd_wide (κ x m D e F : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))))
    (hrad : Γ ⊢[PRAAx] bounded
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)
      (monus (num 4*anchor J) one) (num 4))
    (hhalf : Γ ⊢[PRAAx] le
      (rawDen (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i))
      (two*realNumerator (anchor J)
        (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)))
    (hs : Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J)
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)) qone)
      (anchor J) one)
    (hx : Γ ⊢[PRAAx] canonical x) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (pos : Γ ⊢[PRAAx] bounded x (monus (num 40*anchor J) (num 39)+num 20) (num 40))
    (near : Γ ⊢[PRAAx] distanceBounded
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i) x e F)
    (step : Γ ⊢[PRAAx] le (two*(num 10*e)) F)
    (margin : Γ ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel J κ (reportSplitStage towerLevel J L)) x) m D)
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel J)*e)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*F))
    (size : Γ ⊢[PRAAx] le
      ((num 4779*costCap towerLevel J)*(two*(D * pw (charCap towerLevel J) (count towerLevel))))
      (m*L)) :
    Γ ⊢[PRAAx] φ :=
  mesh_root_absurd_length J L i κ x (num 10) m D e F φ hL hi hrad hhalf hs hx
    (Common.one_le_succ (num 9)) hD he hF near step
    (wide_caps towerLevel J κ (reportSplitStage towerLevel J L) x
      (Common.pos_of_one_le tower_positive) pos) margin room
    size

end Root

/-! ### A direct lower bound at the root -/

/-- **A root of the principal split against a lower bound of the table of its own stage.** A
listed root `ρ` of the split of the stage `k = reportSplitStage q J L` with `|ρ| ≤ anchor J` and
`|T_k(ρ)| ≥ m/D`, `D < m·2^(2(k+1))`, derives every formula. -/
theorem direct_root_absurd (q J L i m D : PTm n) (φ : Fm PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots q J (reportSplitStage q J L))))
    (hz : Γ ⊢[PRAAx] bounded (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)
      (anchor J) one)
    (low : Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L)))
      (entry (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) i)) m D)
    (size : Γ ⊢[PRAAx] lt D (m*unit (two*succ (reportSplitStage q J L)))) :
    Γ ⊢[PRAAx] φ :=
  lower_bounded_absurd _ m D one (unit (two*succ (reportSplitStage q J L))) φ hD (unit_positive _)
    low
    (principal_root_residual q J (reportSplitStage q J L) i (report_split_success q J L hq hL) hi
      hz)
    (lt_congr (one_mul D).eqSymm (.eqRefl _) size)

#print axioms mesh_root_absurd
#print axioms mesh_root_absurd_length
#print axioms mesh_root_absurd_wide
#print axioms direct_root_absurd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsMargin
