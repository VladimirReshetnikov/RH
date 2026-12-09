import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelTowerBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelTowerChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelChangeSearch
import IPRADerivations.Foundations.PowerTactics

/-!
# The large logarithmic derivative at the level 18480 from a failed floor at the modulus one

Notation of `RHLevelChangeSearch`: `P_q = source q J (reportSplitStage q J L + 1)` is the stored
table of `G_q(s) = (s - 1)·L(s, χ₀ mod q)`, a node is `z = chartPoint (vertexCenter J S H j) u`
with `1/2 ≤ Re s ≤ 1`, `E₀(q) = marginDen q J H`, `k_q = prescribedStage q J L`, and
`largeValueAt q J L S H j u τ` states that a point `w` of the segment from the margin point
`m = 1 + it` to `z` has

    |P_q(w)| ≥ 3/(E₀(q)·2^(5τ)),    |P_q'(w)/P_q(w)| ≥ 5τ/3,    |w - m| ≤ 1/2.

The level is `Q = towerLevel = 1·2·3·5·7·11·8` (the numeral 18480,
`RHLevelTowerChain.tower_level_eq`), `C = costCap Q J = 2^56·(32·size Q J)^4` and
`B = majorantBits 1 J`.

* `failed_floor_small`: a failed source floor `|P_1(z)| < 3/2^(μ_1+2)` at the node gives

      |P_18480(z)| ≤ 4779·C/2^(k_1)

  at the same node, for every `J` (composition of the six steps of `RHLevelTowerChain.tower_small`
  with the uniform accuracies `RHLevelTowerBudget.cost_cap`, `stage_mono`).
* `tower_pay`: the stage payment `cost Q J·D_Q ≤ 2^(k_Q)` of the line one at the level `Q`, and
  `tower_fit`: `4779·C/2^(k_1) ≤ 3/(E₀(Q)·2^(5τ) + 1)`; both under the one condition

      `hroom`:  5τ + 1753 ≤ 56·B                                    (`RHLevelTowerBudget.master`).

* `failed_floor_at_18480`: under `hroom`, the failed floor at the modulus one gives
  `largeValueAt towerLevel J L S H j u τ` (`RHLevelChangeSearch.small_value_large` with
  `F = E₀(Q)·2^(5τ) + 1`).
* `failed_floor_at_18480_report`: at the report height `J = reportJT 1 y` the condition holds
  for `τ = 332` (`B ≥ 61`): the threshold of the logarithmic derivative is `5·332/3 > 553`.

Not proved here: `hroom` is a hypothesis of `failed_floor_at_18480` for a general `J` (it fails
for small `J`; at `J = reportJT 1 y` it is derived for `τ ≤ 332`). The node facts (`8 ≤ L`,
`1 ≤ S`, `H ≤ J + 8`, `j ≤ 2HS`, `|u| ≤ 1`, `1/2 ≤ Re s ≤ 1`) and the failed floor are
hypotheses, as in `RHLevelChangeSearch`. No contradiction is derived from the large logarithmic
derivative, and no relation between the logarithmic derivatives of the tables of the levels 1
and 18480 at a common point.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelTowerLarge

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalOrdinateBand (rate)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded)
open OneSidedReportScaleTerms (reportJT)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RHLargeValueSearch (largeValueAt marginDen)
open RHLevelChangeSearch (small_value_large)
open RHSourceFloorRegion (failedFloorAt failed_bounded)
open RHLevelTowerBudget (costCap cost_cap cost_cap_positive stage_mono stage_le_mesh master
  drop_factors fit_arith start_arith report_room)
open RHLevelTowerChain (towerLevel tower_cap tower_positive tower_small)

/-! ### The small value at the level 18480 -/

section Small

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **A failed source floor at the modulus one gives a small value at the level 18480**, at the
same node: `|P_18480(z)| ≤ 4779·costCap/2^(k_1)`. -/
theorem failed_floor_small (J L S H j u : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (failed : Γ ⊢[PRAAx] failedFloorAt one J L S H j u) :
    Γ ⊢[PRAAx] bounded (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
      (chartPoint (vertexCenter J S H j) u))
      (num 4779*costCap towerLevel J) (unit (prescribedStage one J L)) := by
  have hQ : Γ ⊢[PRAAx] le one (towerLevel : PTm n) := tower_positive
  have start : Γ ⊢[PRAAx] bounded (evaluate (source one J (succ (reportSplitStage one J L)))
      (chartPoint (vertexCenter J S H j) u))
      (num 3*costCap towerLevel J) (unit (prescribedStage one J L)) :=
    bounded_radius_mono _ (num 3) (unit (meshExponent one J L+two)) _ _ (unit_positive _)
      (unit_positive _)
      (start_arith (costCap towerLevel J) (unit (prescribedStage one J L))
        (unit (meshExponent one J L+two)) (cost_cap_positive towerLevel J hQ) (stage_le_mesh J L))
      (failed_bounded failed)
  exact tower_small J S H j u L (costCap towerLevel J) (unit (prescribedStage one J L)) hL hS hH
    hj hu hhalf hab (unit_positive _) (fun q hq => cost_cap towerLevel J q hQ hq)
    (fun q hq => stage_mono q J L hq) start

/-! ### The payments at the level 18480 -/

/-- **The stage payment of the line one at the level 18480.** -/
theorem tower_pay (J L H τ : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hroom : Γ ⊢[PRAAx] le (num 5*τ+num 1753) (num 56*majorantBits one J)) :
    Γ ⊢[PRAAx] le (cost towerLevel J*denominator towerLevel J (H+num 4) (rate towerLevel J))
      (unit (prescribedStage towerLevel J L)) := by
  have hQ : Γ ⊢[PRAAx] le one (towerLevel : PTm n) := tower_positive
  have M := master towerLevel J L H τ hQ tower_cap hL hH hroom
  have below : Γ ⊢[PRAAx] le (costCap towerLevel J*
      (denominator towerLevel J (H+num 4) (rate towerLevel J)+num 12*towerLevel))
      (unit (prescribedStage one J L)) :=
    drop_factors (unit (num 12)) _ (unit (num 5*τ)) _ (unit_positive _) (unit_positive _) M
  exact le_trans
    (Common.mul_le_mul (le_trans (le_succ_self _) (cost_cap towerLevel J towerLevel hQ (le_refl _)))
      (le_add_right (denominator towerLevel J (H+num 4) (rate towerLevel J)) (num 12*towerLevel)))
    (le_trans below (stage_mono towerLevel J L hQ))

/-- **The accumulated error fits under the room of the search at the level 18480**:
`4779·costCap/2^(k_1) ≤ 3/(E₀·2^(5τ) + 1)`. -/
theorem tower_fit (J L H τ : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hroom : Γ ⊢[PRAAx] le (num 5*τ+num 1753) (num 56*majorantBits one J)) :
    Γ ⊢[PRAAx] le ((num 4779*costCap towerLevel J)*
        succ ((denominator towerLevel J (H+num 4) (rate towerLevel J)+num 12*towerLevel)*
          unit (num 5*τ)))
      (num 3*unit (prescribedStage one J L)) := by
  have hQ : Γ ⊢[PRAAx] le one (towerLevel : PTm n) := tower_positive
  have M := master towerLevel J L H τ hQ tower_cap hL hH hroom
  have hD : Γ ⊢[PRAAx] le one (denominator towerLevel J (H+num 4) (rate towerLevel J)) :=
    Common.one_le_succ _
  have hE : Γ ⊢[PRAAx] le one
      (denominator towerLevel J (H+num 4) (rate towerLevel J)+num 12*towerLevel) :=
    le_trans hD (le_add_right _ _)
  have M' : Γ ⊢[PRAAx] le (num 4096*((costCap towerLevel J*
      (denominator towerLevel J (H+num 4) (rate towerLevel J)+num 12*towerLevel))*
        unit (num 5*τ))) (unit (prescribedStage one J L)) :=
    le_congr (congrMul (pw_numeral 2 12) (.eqRefl _)) (.eqRefl _) M
  exact fit_arith (costCap towerLevel J)
    (denominator towerLevel J (H+num 4) (rate towerLevel J)+num 12*towerLevel) (unit (num 5*τ))
    (unit (prescribedStage one J L)) (positive_product _ _ hE (unit_positive _)) M'

end Small

/-! ### The large value at the level 18480 -/

section Large

variable {k : ℕ} {Δ : List (Fm PTm (k+1))}

/-- **From a failed source floor at the modulus one to a large logarithmic derivative of the
principal table of the level 18480**, at a point of the same horizontal segment. -/
theorem failed_floor_at_18480 (J L S H j u τ : PTm (k+1))
    (hL : Δ ⊢[PRAAx] le (num 8) L) (hS : Δ ⊢[PRAAx] le one S)
    (hH : Δ ⊢[PRAAx] le H (J+num 8)) (hj : Δ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Δ ⊢[PRAAx] bounded u one one) (hτ : Δ ⊢[PRAAx] le one τ)
    (hroom : Δ ⊢[PRAAx] le (num 5*τ+num 1753) (num 56*majorantBits one J))
    (hhalf : Δ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Δ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (failed : Δ ⊢[PRAAx] failedFloorAt one J L S H j u) :
    Δ ⊢[PRAAx] largeValueAt towerLevel J L S H j u τ := by
  have hQ : Δ ⊢[PRAAx] le one (towerLevel : PTm (k+1)) := tower_positive
  have pay := tower_pay J L H τ hL hH hroom
  have fit : Δ ⊢[PRAAx] le ((num 4779*costCap towerLevel J)*
      succ (marginDen towerLevel J H*unit (num 5*τ))) (num 3*unit (prescribedStage one J L)) :=
    tower_fit J L H τ hL hH hroom
  have small := failed_floor_small J L S H j u hL hS hH hj hu hhalf hab failed
  have small' := bounded_radius_mono _ _ _ (num 3)
    (succ (marginDen towerLevel J H*unit (num 5*τ))) (unit_positive _) (Common.one_le_succ _) fit
    small
  exact small_value_large towerLevel J L S H j u τ
    (succ (marginDen towerLevel J H*unit (num 5*τ))) hQ hL hS hH hj hu hτ pay hhalf hab
    (Common.one_le_succ _) small' (le_refl (succ (marginDen towerLevel J H*unit (num 5*τ))))

/-- **The large value at the level 18480 at the report height of the modulus one**, for the
threshold `τ = 332`. -/
theorem failed_floor_at_18480_report (y L S H j u : PTm (k+1))
    (hL : Δ ⊢[PRAAx] le (num 8) L) (hS : Δ ⊢[PRAAx] le one S)
    (hH : Δ ⊢[PRAAx] le H (reportJT one y+num 8)) (hj : Δ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Δ ⊢[PRAAx] bounded u one one)
    (hhalf : Δ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter (reportJT one y) S H j) u))
      (two*realNumerator (anchor (reportJT one y))
        (chartPoint (vertexCenter (reportJT one y) S H j) u)))
    (hab : Δ ⊢[PRAAx] le (realNumerator (anchor (reportJT one y))
        (chartPoint (vertexCenter (reportJT one y) S H j) u))
      (rawDen (chartPoint (vertexCenter (reportJT one y) S H j) u)))
    (failed : Δ ⊢[PRAAx] failedFloorAt one (reportJT one y) L S H j u) :
    Δ ⊢[PRAAx] largeValueAt towerLevel (reportJT one y) L S H j u (num 332) :=
  failed_floor_at_18480 (reportJT one y) L S H j u (num 332) hL hS hH hj hu
    (Common.one_le_succ (num 331)) (report_room y) hhalf hab failed

#print axioms failed_floor_small
#print axioms tower_pay
#print axioms tower_fit
#print axioms failed_floor_at_18480
#print axioms failed_floor_at_18480_report

end Large

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelTowerLarge
