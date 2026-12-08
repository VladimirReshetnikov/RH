import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerFinalParameters
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerFinalSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerStripReduction

/-!
# Primes congruent to one in the dyadic windows of a fixed-base tower

`tower_supply`: the object formula `towerSupply supplyThreshold` is derivable in the empty context. In
words, for natural numbers `M`, `A`, `e`, `W` with

    1 ≤ M,   4 ∣ M,   2 ≤ e,   M^e ≤ W^A,   supplyThreshold(M, A) ≤ W,

every dyadic window `[L, 2^W·L]` with `2^W ≤ L ≤ 2^(W^A)` contains a prime `p ≡ 1 (mod M^e)`. The
threshold `supplyThreshold` is an explicit term in `M` and `A`. The theorem has no hypothesis.

The proof is `PrimeWindowTowerStripReduction.tower_supply_of_parameters` at the parameters of
`PrimeWindowTowerFinalParameters`.

`tower_supply_at`: the statement at arbitrary terms in an arbitrary context.

`principal_norm_above_cutoff`: the principal norm data at the cofinal base, for every cutoff
`x ≥ cutoffWithSupply supplyThreshold s t`. This is
`PrimeWindowSupplyCofinal.principal_norm_above_supply_cutoff` without its prime-distribution
hypothesis. The remaining hypotheses are those on the sources and on the divisibility of the moduli.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalSupply

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (normData)
open PrincipalLevelModulus (progressionModulus)
open PrimeWindowSupplyCofinal (cutoffWithSupply principal_norm_above_supply_cutoff)
open PrimeWindowSupplyReduction (startSupply)
open PrimeWindowSupplyTower (start_supply_of_tower towerSupply)
open PrimeWindowTowerFinalCaps
open PrimeWindowTowerFinalParameters
open PrimeWindowTowerFinalScale
open PrimeWindowTowerFinalSubstitution (context_large context_level_bound inst_supply_threshold
  supplyThreshold)
open PrimeWindowTowerRefutation (towerContext)
open PrimeWindowTowerScheduleTerms (le_unit)
open PrimeWindowTowerStripReduction (context_two tower_supply_of_parameters)
open PrimeWindowTowerWindowReduction (context_base)

/-- **The fixed-base tower statement.** -/
theorem tower_supply : ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply supplyThreshold := by
  let M : PTm 5 := var 1
  let A : PTm 5 := var 2
  let e : PTm 5 := var 3
  let W : PTm 5 := var 4
  let L : PTm 5 := var 0
  let N := scale W
  let V := bulk A W
  let ρ := load M A e W L
  have large : towerContext supplyThreshold ⊢[PRAAx] le (threshold M A) W := context_large
  have hN : towerContext supplyThreshold ⊢[PRAAx] le one N := scale_positive W
  have hV : towerContext supplyThreshold ⊢[PRAAx] le one V := bulk_positive A W
  have wide : towerContext supplyThreshold ⊢[PRAAx] le W V := width_le M A W large
  have power : towerContext supplyThreshold ⊢[PRAAx] le (pw W A) V := power_le M A W large
  have level : towerContext supplyThreshold ⊢[PRAAx] le (pw M e) V :=
    le_trans (context_level_bound supplyThreshold) power
  have floor := threshold_le_scale M A W large
  have hq : towerContext supplyThreshold ⊢[PRAAx] le one (pw M e) :=
    pw_one_le (context_base supplyThreshold) e
  have gapUs : towerContext supplyThreshold ⊢[PRAAx] le (W+pw W A) (two*V) := by
    ipra_le sl wide+sl power
  exact tower_supply_of_parameters supplyThreshold (levelExponent A) zero one N V ρ (diskRadius W)
    (modelLoad M A e W L) (circleX W) V (kernelTop A W) (kernelDen A W) (kernelClock A W L) zero
    (centerIndex A) (contourCap A W)
    level floor hV hV (le_refl V) (le_refl one) (Common.one_le_succ (num 7))
    (total_radius_le M (levelExponent A) e zero N hN level floor)
    (le_add_right _ _)
    (pays_mesh M e zero N V ρ _ (radius_load M A e W L))
    (pays_mesh M e zero N V ρ _ (strip_load M A e W L))
    (le_trans (start_load M A e W L) (accuracy_le_cutoff M e zero N V ρ hV))
    (Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hV)
    (le_congr (curvature_eq A W).eqSymm (.eqRefl _) (le_refl _))
    (kernel_radius_large M A W L large)
    (kernel_clock_pays A W L)
    (le_trans (degree_load M A e W L) (accuracy_le_precision M e zero one N V ρ))
    (center_index_le A W L)
    (center_large M A W large)
    (width_pays M A W large)
    gapUs
    (tail_cap_le (pw M e) V hq level)
    (shallow_cap_le M e (levelExponent A) zero N V (pw W A) hN hq level power (square_le A W) level
      floor)
    (le_trans (le_unit (modelLoad M A e W L))
      (GaussianExponentialReference.unit_monotone (le_succ_self _)))
    (pays_mesh M e zero N V ρ _ (function_le M A e W L))
    (le_trans (class_le M A e W L) (le_unit ρ))
    (pays_mesh M e zero N V ρ _ (head_le M A e W L))
    (le_trans (le_trans (row_le M A e W L) (accuracy_le_precision M e zero one N V ρ)) (le_unit _))

/-- **The tower statement at arbitrary terms.** -/
theorem tower_supply_at {n : ℕ} {Γ : List (Fm PTm n)} (M A e W : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (four : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw W A))
    (large : Γ ⊢[PRAAx] le (threshold M A) W) :
    Γ ⊢[PRAAx] startSupply (pw M e) W A :=
  start_supply_of_tower supplyThreshold tower_supply M A e W hM four he level
    ((inst_supply_threshold M A).symm ▸ large)

/-- **The principal norm data without a prime-distribution hypothesis.** -/
theorem principal_norm_above_cutoff {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    Γ ⊢[PRAAx] normData s.twist (progressionModulus s.leftModulus s.twist x)
      (cofinalBase s x t) (windowWidth s x t) :=
  principal_norm_above_supply_cutoff supplyThreshold tower_supply s x t srcF srcG large sixteen
    twistDivides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalSupply
