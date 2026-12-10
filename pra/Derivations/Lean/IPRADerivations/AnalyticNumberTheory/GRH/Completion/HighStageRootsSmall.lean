import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledRootResidual

/-!
# A root of the principal split of the modulus one is a small value of the table of the level 18480

Notation. `L ≥ 8` is an arbitrary length term, `J` an arbitrary chart level, `A = anchor J`,

    `k = reportSplitStage 1 J L`,   `k_1 = prescribedStage 1 J L = k + 1`,

`R = PrincipalTaylorSplit.roots 1 J k` the root list of the principal split of the modulus one at
the stage `k`, `P_q = source q J (reportSplitStage q J L + 1)` the stored principal table of the
level `q`, `Q = towerLevel = 18480`, `C = costCap Q J`.

## Results

* `stage_readback`: `reportSplitStage q J L + 1 = prescribedStage q J L`.
* `root_small_one`: a listed root `ρ = R_i` with `|ρ| ≤ A − 1/4` has
  `|P_1(ρ)| ≤ 3C/2^(k_1)` (from `CutTransferPoint.principal_root_residual`,
  `|P_1(ρ)| ≤ 1/2^(2(k+1))`; the split succeeds by `report_split_success`).
* `root_small_tower`: if moreover `Re s ≥ 1/2` and `|s| ≤ A` at `ρ`, then

      `|P_Q(ρ)| ≤ 4779·C/2^(k_1)`

  (`HighStageRootsLevel.point_tower_small_budget`; the root is canonical by
  `principal_roots_canonical`).
* `stage_exceeds_length`: `2·L ≤ 2^(k_1)`. The stage grows with the length term without bound.
* `size_of_length`: `X < a·2^(k_1)` from `1 ≤ X` and `X ≤ a·L`. Every size condition of the form
  "`2^(k_1)` exceeds a quantity that does not contain `L`" is therefore a lower bound on `L`.

The stage is of the form `reportSplitStage 1 J L`, not an arbitrary term: the level change compares
the tables of the levels `1, 2, 6, …, 18480` at the prescribed stages of ONE length term `L`
(`prescribedStage q J L = majorantBits q J·(13 + 11·binaryLength (128·L)) + 4`), and `L` is free.

Not proved here: the three bounds on the root (`|ρ| ≤ A − 1/4`, `Re s ≥ 1/2`, `|s| ≤ A`) are
hypotheses; `HighStageRootsCut` derives them for a root near a mesh point right of the lowered cut.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsSmall

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (canonical evaluate qadd)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open PrincipalTaylorSplit (source)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedPrincipalLeftBinMark (principalRoots)
open RHLevelTowerBudget (costCap cost_cap_positive)
open RHLevelTowerChain (towerLevel tower_positive)
open CutTransferPoint (principal_root_residual)
open HighStageRootsLevel (point_tower_small_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The stage -/

/-- `reportSplitStage q J L + 1 = prescribedStage q J L`. -/
theorem stage_readback (q J L : PTm n) :
    Γ ⊢[PRAAx] succ (reportSplitStage q J L) ≐ prescribedStage q J L := by
  have h : Γ ⊢[PRAAx] le one (prescribedStage q J L) :=
    le_trans Common.one_le_two (le_add_right two _)
  exact (Common.pos_of_one_le h).eqSymm

/-- **The stage exceeds the length term**: `2·L ≤ 2^(prescribedStage 1 J L)`. -/
theorem stage_exceeds_length (J L : PTm n) :
    Γ ⊢[PRAAx] le (two*L) (unit (prescribedStage one J L)) := by
  let g := binaryLength (num 128*L)
  let m := majorantBits one J
  have hm : Γ ⊢[PRAAx] le one m :=
    le_trans (Common.one_le_succ (num 17)) (majorant_caps one J (le_refl one)).andE₁
  have h₁ : Γ ⊢[PRAAx] le (num 128*L) (unit g) := (binary_length_correct (num 128*L)).andE₁
  have h₂ : Γ ⊢[PRAAx] le g (m*(num 13+num 11*g)+num 4) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le g (one*(num 13+num 11*g)))
      (le_trans (mul_le_mul_right (num 13+num 11*g) hm) (le_add_right _ _))
  have h₃ : Γ ⊢[PRAAx] le (unit g) (unit (prescribedStage one J L)) :=
    unit_monotone (le_congr (.eqRefl _) (prescribed_stage_eq one J L).eqSymm h₂)
  exact le_trans (by ipra_le! : Γ ⊢[PRAAx] le (two*L) (num 128*L)) (le_trans h₁ h₃)

/-- **A size inequality against the stage is a lower bound on the length term**:
`X < a·2^(prescribedStage 1 J L)` from `1 ≤ X` and `X ≤ a·L`. -/
theorem size_of_length (J L X a : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (h : Γ ⊢[PRAAx] le X (a*L)) :
    Γ ⊢[PRAAx] lt X (a*unit (prescribedStage one J L)) := by
  have big := mul_le_mul_left a (stage_exceeds_length (Γ := Γ) J L)
  change Γ ⊢[PRAAx] le (succ X) (a*unit (prescribedStage one J L))
  exact le_trans (by ipra_le! with [hX, h] : Γ ⊢[PRAAx] le (succ X) (a*(two*L))) big

/-! ### A root of the split of the modulus one -/

section Root

variable (J L i : PTm n)

/-- **The residual of the split at a listed root, against the stage `k_1`**:
`|P_1(ρ)| ≤ 3C/2^(k_1)`. -/
theorem root_small_one (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hi : Γ ⊢[PRAAx] lt i (length (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))))
    (hrad : Γ ⊢[PRAAx] bounded
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i)
      (monus (num 4*anchor J) one) (num 4)) :
    Γ ⊢[PRAAx] bounded (evaluate (source one J (succ (reportSplitStage one J L)))
        (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i))
      (num 3*costCap towerLevel J) (unit (prescribedStage one J L)) := by
  let k := reportSplitStage one J L
  let ρ := entry (PrincipalTaylorSplit.roots one J k) i
  have hA := anchor_positive (Γ := Γ) J
  have hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status one J k ≐ one :=
    report_split_success one J L (le_refl one) hL
  have h4 : Γ ⊢[PRAAx] le one (num 4*anchor J) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hA
  have hz : Γ ⊢[PRAAx] bounded ρ (anchor J) one :=
    bounded_radius_mono ρ _ (num 4) (anchor J) one (Common.one_le_succ (num 3)) (le_refl one)
      (by ipra_le! with [eq_add_of_le h4]) hrad
  have resid := principal_root_residual one J k i hs hi hz
  have hC : Γ ⊢[PRAAx] le one (num 3*costCap towerLevel J) :=
    Common.one_le_mul _ _ (Common.one_le_succ two) (cost_cap_positive towerLevel J tower_positive)
  have mono : Γ ⊢[PRAAx] le (unit (prescribedStage one J L)) (unit (two*succ k)) :=
    unit_monotone (le_congr (stage_readback one J L) (.eqRefl _)
      (by ipra_le! : Γ ⊢[PRAAx] le (succ k) (two*succ k)))
  exact bounded_radius_mono _ one (unit (two*succ k)) _ (unit (prescribedStage one J L))
    (unit_positive _) (unit_positive _)
    (le_congr (one_mul _).eqSymm (.eqRefl _)
      (le_trans mono (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*succ k)) hC))))
    resid

/-- **A root of the split of the modulus one is a small value of the table of the level 18480**:
`|P_Q(ρ)| ≤ 4779·C/2^(k_1)`. -/
theorem root_small_tower (hL : Γ ⊢[PRAAx] le (num 8) L)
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
      (anchor J) one) :
    Γ ⊢[PRAAx] bounded (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
        (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i))
      (num 4779*costCap towerLevel J) (unit (prescribedStage one J L)) := by
  have hc : Γ ⊢[PRAAx] canonical
      (entry (PrincipalTaylorSplit.roots one J (reportSplitStage one J L)) i) :=
    canonical_coefficient_at (principalRoots one J L) i
      (principal_roots_canonical one J L (le_refl one) hL) hi
  exact point_tower_small_budget J _ L hL hc hrad hhalf hs (root_small_one J L i hL hi hrad)

end Root

#print axioms stage_exceeds_length
#print axioms size_of_length
#print axioms root_small_one
#print axioms root_small_tower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsSmall
