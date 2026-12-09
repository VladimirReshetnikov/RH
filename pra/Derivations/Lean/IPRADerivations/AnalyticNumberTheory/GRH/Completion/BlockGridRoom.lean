import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockGridChoice

/-!
# The source and the horizon of the grid placed at the start of a scale block

For the grid `chosenGrid g s₀ F L` of `BlockGridChoice` and its block grid
`frozenGrid g s₀ F L = blockGrid (chosenGrid g s₀ F L) s₀ n₀` this module derives the two remaining
arithmetic guards of `BlockCoverPole.block_pole_contradiction` at the base datum `x`:

* `frozen_ready`: `sourceReady (frozenGrid g s₀ F L) x`. Its four conditions are: the dyadic clock
  `c = min(p, c_g)` is at most the log clock `p` (by the choice of `c`); the modulus of the frozen
  source is the left modulus of `s₀`, positive by the hypothesis `hq`; the shift denominator is
  positive (hypothesis `hv`); and the mesh of the frozen source is the mesh of `p`, because `p` is
  chosen as the log clock of the frozen configuration (an identity of programs).

* `frozen_room`: `gridRoom (frozenGrid g s₀ F L) A x`, i.e. `1 ≤ u` (hypothesis `hu`) and
  `2 · 2 ^ d · (b · m) ≤ H!` for every number of doublings `d` with `d + 1 ≤ M`. The proof:

    `b · m = 2 ^ c · 4 · 2 ^ (p ∸ c) = 4 · 2 ^ p = mesh p`          (since `c ≤ p`),
    `2 · 2 ^ d · b · m = mesh p · 2 ^ (d + 1) ≤ mesh p · 2 ^ M`,
    `2 ^ M = a ≤ a ^ 3 ≤ S`                                          (`a` the frozen scale,
                                                                      `S` the coarse denominator),
    `mesh p · (S + 1) ≤ L ≤ H ≤ H!`                                  (`L` the harmonic horizon of
                                                                      the left source).

  The scale of the frozen configuration is `2 ^ M` because the representative `n₀ = 2 ^ (e M)` is
  the first cutoff of the block of index `M` (`frozen_scale_eq`); the coarse denominator of the
  shared grid is at least the cube of the scale (`PrimeRemainderPairedSourceConfiguration.coarse_grid_paid`),
  and the harmonic horizon of each source is at least `mesh p · (S + 1)`
  (`PrimeRemainderSharedEulerClocks.harmonic_horizon_payments`). No growth of the factorial is
  used beyond `H ≤ H!`: the block number `M` is chosen above the doubling budget, and the scale
  `2 ^ M` pays the factor `2 ^ (d + 1)`.

Not proved here: the three positivity conditions `hq : 1 ≤ q(x)` (left modulus of `s₀`),
`hu : 1 ≤ u(x)`, `hv : 1 ≤ v(x)` (shift of `g`) are hypotheses; `d + 1 ≤ M` is a hypothesis of
`frozen_room_bound`, discharged in `BlockGridPole` from a bound on the largest argument floor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockGridRoom

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open ActualScheduleFamily (baseDoublings)
open BlockCoverFloor (gridRoom)
open BlockGridChoice
  (blockNumber chosenClock chosenGrid exponent_positive frozenGrid frozenLog representative
    representative_in_block)
open NearRowsBlockGrid (blockConfig chosen_scale_at)
open NearRowsBlockScale (chosen_scale_on_block)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen sourceReady)
open PrimeRemainderPairedSourceConfiguration
  (Inputs commonGrid coarse_grid_paid harmonicHorizon harmonic_horizons_paid sourceStages)
open PrimeRemainderRationalEntrySchedule (coarseFloor)
open PrimeRemainderSharedEulerClocks (harmonic_horizon_payments laterHarmonicHorizon later_harmonic_at)
open PrimeRemainderSharedScanSchedule (sharedCoarseFloor)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Facts about the paired source configuration -/

/-- The harmonic horizon of a source pays `mesh p · (S + 1)`, with `p` its log clock and `S` the
coarse denominator of the shared grid. -/
theorem source_horizon_floor (s : Inputs) (q : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (scalarAt (sourceStages s q).log x)*
        succ (scalarAt (commonGrid s).denominator x))
      (scalarAt (sourceStages s q).arithmeticHorizon x) := by
  show Γ ⊢[PRAAx] le _
    (scalarAt (laterHarmonicHorizon (sourceStages s q).log (commonGrid s).denominator _ _ s.harmonicMin) x)
  rw [later_harmonic_at]
  exact (harmonic_horizon_payments _ _ _ _ _).andE₂.andE₂.andE₁

/-- The shared coarse floor is at least its first argument. -/
theorem coarse_floor_ge (A Q K W demand : PTm n) :
    Γ ⊢[PRAAx] le A (sharedCoarseFloor A Q K W demand) := by
  unfold sharedCoarseFloor coarseFloor; exact le_trans (le_add_right _ _) (le_add_right _ _)

/-! ### Readings of the frozen grid -/

theorem clock_at (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    scalarAt (chosenClock g s₀ F L) x =
      monus (scalarAt (frozenLog g s₀ F L) x) (monus (scalarAt (frozenLog g s₀ F L) x) (scalarAt g.gridClock x)) := by
  simp only [chosenClock, scalarAt, PTm.subst_monus]

theorem clock_le (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (chosenClock g s₀ F L) x) (scalarAt (frozenLog g s₀ F L) x) := by
  rw [clock_at]; exact Common.monus_le_self _ _

/-- **The scale of the frozen configuration is `2 ^ M`.** -/
theorem frozen_scale_eq (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (blockConfig (chosenGrid g s₀ F L) s₀ (representative g F L)).geometry.scale x ≐
      pw two (scalarAt (blockNumber g F L) x) := by
  have read : scalarAt (blockConfig (chosenGrid g s₀ F L) s₀ (representative g F L)).geometry.scale x =
      PrimeRemainderAdmissibleScale.chosenNearScale (scalarAt (representative g F L) x)
        (scalarAt (BlockGridChoice.scaleExponent g) x) :=
    chosen_scale_at _ _ x
  rw [read]
  exact chosen_scale_on_block _ _ _ (exponent_positive g x)
    (representative_in_block g F L x).andE₁ (representative_in_block g F L x).andE₂

/-! ### The guard `ready` -/

/-- **The source of the frozen grid is ready.** -/
theorem frozen_ready (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] sourceReady (frozenGrid g s₀ F L) x := by
  refine .andI (clock_le g s₀ F L x) (.andI hq (.andI hv ?_))
  show Γ ⊢[PRAAx] scalarAt (GammaEulerConstantName.mesh (frozenLog g s₀ F L)) x ≐
    GammaEulerConstantName.mesh (scalarAt (frozenLog g s₀ F L) x)
  simp only [scalarAt, GammaEulerConstantName.subst_mesh]; exact .eqRefl _

/-! ### The guard `room` -/

/-- **The horizon of the frozen grid pays every window of at most `M - 1` doublings.** -/
theorem frozen_room_bound (g : Grid) (s₀ : Inputs) (F L : PTm 1) (d x : PTm n)
    (hd : Γ ⊢[PRAAx] le (succ d) (scalarAt (blockNumber g F L) x)) :
    Γ ⊢[PRAAx] le (two*(pw two d*(nodeDen (frozenGrid g s₀ F L) x*meshScale (frozenGrid g s₀ F L) x)))
      (fact (scalarAt (frozenGrid g s₀ F L).source.horizon x)) := by
  let s := blockConfig (chosenGrid g s₀ F L) s₀ (representative g F L)
  let p := scalarAt (frozenLog g s₀ F L) x
  have lhs : Γ ⊢[PRAAx] two*(pw two d*(nodeDen (frozenGrid g s₀ F L) x*meshScale (frozenGrid g s₀ F L) x)) ≐
      GammaEulerConstantName.mesh p*pw two (succ d) := by
    show Γ ⊢[PRAAx] two*(pw two d*(pw two (scalarAt (chosenClock g s₀ F L) x)*
      (num 4*pw two (monus p (scalarAt (chosenClock g s₀ F L) x))))) ≐ (num 4*pw two p)*pw two (succ d)
    ipra_pow_eq with [(eq_add_of_le (clock_le g s₀ F L x)).eqSymm]
  have scale : Γ ⊢[PRAAx] le (pw two (scalarAt (blockNumber g F L) x)) (scalarAt (commonGrid s).denominator x) := by
    ipra_rw [← frozen_scale_eq g s₀ F L x]
    exact le_trans (le_base_pw (Common.one_le_succ (num 2)))
      (le_trans (coarse_floor_ge _ _ _ _ _) (coarse_grid_paid s x).andE₂.andE₂)
  have window : Γ ⊢[PRAAx] le (pw two (succ d)) (succ (scalarAt (commonGrid s).denominator x)) :=
    le_trans (by ipra_pow_le with [hd] : Γ ⊢[PRAAx] le (pw two (succ d)) (pw two (scalarAt (blockNumber g F L) x)))
      (by ipra_le! with [scale])
  exact le_congr lhs.eqSymm (.eqRefl _) (le_trans (mul_le_mul_left _ window)
    (le_trans (source_horizon_floor s s.leftModulus x)
      (le_trans (harmonic_horizons_paid s x).andE₁ (le_fact _))))

/-- **The guard `room` of the frozen grid** at an argument floor `A` whose number of doublings is
below the block number. -/
theorem frozen_room (g : Grid) (s₀ : Inputs) (F L : PTm 1) (A x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hd : Γ ⊢[PRAAx] le (succ (baseDoublings (frozenGrid g s₀ F L) A x)) (scalarAt (blockNumber g F L) x)) :
    Γ ⊢[PRAAx] gridRoom (frozenGrid g s₀ F L) A x :=
  .andI hu (frozen_room_bound g s₀ F L _ x hd)

#print axioms source_horizon_floor
#print axioms frozen_scale_eq
#print axioms frozen_ready
#print axioms frozen_room_bound
#print axioms frozen_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockGridRoom
