import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainFrozen

/-!
# The anchored one-block grid: anchor, clock and windows

For a grid `g`, a configuration `s₀` and a demand bound `F` (a program of the datum), `OneBlockChoice`
builds the grid `oneFrozen g s₀ F`: near order `j = ⌊D/214⌋` (`D = 2 + ⌊2 F v/u⌋` the doubling
budget), block index `M = D + L + 1` (`L` the cutoff floor of the cofinal near bound at the order
`j + 1`), first node cutoff `n₀ = 2^E`, `E = e M`, `e = 62501 + 214 (j + 1)`, dyadic clock
`c = min(p, c_g)` (`p` the log clock of the frozen configuration, `c_g` the requested clock of `g`),
denominator `b = 2^c`, offset `b (n₀ ∸ 2)`, and the window `W = 2^D · n₀ · b`.

The anchored continuation (`SplitChainPole.anchored_pole_contradiction`) needs, besides the density
inputs, the two guards `anchorRoom` (`2^r b ≤ b + o ≤ 2 · 2^r b`) and `clockRoom` (`c + r ≤ p`) for an
anchor exponent `r`. The anchor is `r = E - 1` (`AnchoredChainFrozen.frozenAnchor`): `2^r b = b n₀/2`,
one doubling below the first node `b + o = b (n₀ - 1)`.

## The clock

`clockRoom` asks `c + E - 1 ≤ p`. The log clock `p` of the frozen configuration is
`laterLogClock … + (… + (logMin + …))`: it contains the free field `logMin` of the configuration
additively (`log_min_le`). The grid below therefore uses the configuration

  `clockInputs g s₀ F = s₀` with `logMin := logMin(s₀) + (c_g + e M)`           (`clockInputs`),

so that `p ≥ c_g + E` and `c = min(p, c_g) = c_g`. There is no circularity: the cutoff floor `L`, the
block index `M`, the exponent `e` and the representative `n₀` do not read `logMin` (they read the
moduli, the twist and the length of the configuration), so they are the same for `s₀` and for
`clockInputs g s₀ F` (by `rfl`). The extra summand `logMin(s₀)` stays free.

## Results (arbitrary terms, arbitrary context)

With `clockGrid g s₀ F = oneFrozen g (clockInputs g s₀ F) F` and
`clockAnchor g s₀ F = E - 1`:

* `log_min_le`: `logMin(s) ≤ p` for the log clock `p` of every source stage of `s`;
* `clock_room`: `clockRoom (clockGrid g s₀ F) (clockAnchor g s₀ F) x`, i.e. `c + E - 1 ≤ p`;
* `clock_anchor_room`: `anchorRoom (clockGrid g s₀ F) (clockAnchor g s₀ F) x`
  (`AnchoredChainFrozen.frozen_anchor_room`);
* `anchored_window_top`: for every argument floor `A ≤ F(x)` the window of the anchored stage family,
  `2^(D_A) · 2^(c + E - 1)`, is at most `W = 2^D · n₀ · b`: the anchored windows lie inside the
  one-block window;
* `first_window_top`: the same for the unanchored window `2^(D_A) · b` of `BlockCoverFloor`;
* `clock_grid_room`: `gridRoom (clockGrid g s₀ F) A x` for `A ≤ F(x)` from `1 ≤ u(x)`
  (from `OneBlockRoom.one_room`).

Not proved here: nothing is assumed beyond the displayed hypotheses `A ≤ F(x)` and `1 ≤ u(x)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockJoinClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ActualScheduleFamily (baseDoublings doublings_stage)
open ActualScheduleWindow (windowAt succ_pred)
open AnchoredChainGrid (anchorGrid anchor_den_at anchorRoom clockRoom anchoredStage)
open AnchoredChainFrozen (frozenAnchor frozen_anchor_at frozen_anchor_room)
open BlockCoverFloor (base_doublings_mono firstWindow gridRoom)
open BlockCoverStage (node_den_stage)
open BlockGridChoice (blockNumber block_number_at chosenClock exponent_positive frozenLog representative_eq
  scaleExponent)
open BlockGridRoom (clock_at)
open OneBlockChoice (oneFloor oneFrozen oneNumber oneRep oneWindow orderGrid rep_two)
open OneBlockRoom (one_room)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen)
open PrimeRemainderPairedSourceConfiguration (Inputs sourceStages)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The log clock pays `logMin` -/

/-- **The log clock of a source stage is at least the field `logMin` of the configuration.** -/
theorem log_min_le (s : Inputs) (q : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt s.logMin x) (scalarAt (sourceStages s q).log x) := by
  have h : ∀ a b c d e : PTm 1, Γ ⊢[PRAAx] le (scalarAt d x) (scalarAt (a+(b+(c+(d+e)))) x) := by
    intro a b c d e
    simp only [scalarAt, PTm.subst_add]
    exact le_trans (le_add_right _ _) (le_trans (le_add_left _ _) (le_trans (le_add_left _ _) (le_add_left _ _)))
  exact h _ _ _ _ _

/-! ### The programs -/

/-- **The configuration with the raised log clock**: `logMin := logMin(s₀) + (c_g + e M)`. -/
def clockInputs (g : Grid) (s₀ : Inputs) (F : PTm 1) : Inputs :=
  { s₀ with logMin := s₀.logMin+((orderGrid g F).gridClock+scaleExponent (orderGrid g F)*oneNumber g s₀ F) }

/-- The block floor does not read `logMin`. -/
theorem clock_floor (g : Grid) (s₀ : Inputs) (F : PTm 1) :
    oneFloor g (clockInputs g s₀ F) F = oneFloor g s₀ F := rfl

/-- **The grid**: the one-block grid of the configuration with the raised log clock. -/
abbrev clockGrid (g : Grid) (s₀ : Inputs) (F : PTm 1) : Grid := oneFrozen g (clockInputs g s₀ F) F

/-- **The anchor exponent** `E - 1`, `E = e M`. -/
abbrev clockAnchor (g : Grid) (s₀ : Inputs) (F : PTm 1) : PTm 1 :=
  frozenAnchor (orderGrid g F) F (oneFloor g (clockInputs g s₀ F) F)

/-- `1 ≤ e M`. -/
theorem exponent_block_positive (g : Grid) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le one (scalarAt (scaleExponent g) x*scalarAt (blockNumber g F L) x) :=
  Common.one_le_mul _ _ (exponent_positive g x) (by rw [block_number_at]; exact Common.one_le_succ _)

/-! ### The two guards of the anchor -/

/-- **The clock guard** `c + E - 1 ≤ p`. -/
theorem clock_room (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] clockRoom (clockGrid g s₀ F) (clockAnchor g s₀ F) x := by
  let s₁ := clockInputs g s₀ F
  let g₁ := orderGrid g F
  let L₁ := oneFloor g s₁ F
  let p := scalarAt (frozenLog g₁ s₁ F L₁) x
  let cg := scalarAt g₁.gridClock x
  let E := scalarAt (scaleExponent g₁) x*scalarAt (blockNumber g₁ F L₁) x
  show Γ ⊢[PRAAx] le (scalarAt (chosenClock g₁ s₁ F L₁) x+scalarAt (frozenAnchor g₁ F L₁) x) p
  rw [clock_at, frozen_anchor_at]
  have step : Γ ⊢[PRAAx] le (scalarAt (g₁.gridClock+scaleExponent g₁*blockNumber g₁ F L₁) x)
      (scalarAt (s₀.logMin+(g₁.gridClock+scaleExponent g₁*blockNumber g₁ F L₁)) x) := by
    simp only [scalarAt, PTm.subst_add]
    exact le_add_left _ _
  have log : Γ ⊢[PRAAx] le (scalarAt (s₀.logMin+(g₁.gridClock+scaleExponent g₁*blockNumber g₁ F L₁)) x) p :=
    log_min_le (atNear s₁ (BlockGridChoice.representative g₁ F L₁) (succ g₁.nearOrder)) s₁.leftModulus x
  have hY : scalarAt (g₁.gridClock+scaleExponent g₁*blockNumber g₁ F L₁) x = cg+E := by
    simp only [cg, E, scalarAt, PTm.subst_add, PTm.subst_mul]
  have key : Γ ⊢[PRAAx] le (cg+E) p := by
    have h := le_trans step log
    rw [hY] at h
    exact h
  have hcp : Γ ⊢[PRAAx] le cg p := le_trans (le_add_right _ _) key
  have hc : Γ ⊢[PRAAx] monus p (monus p cg) ≐ cg := Common.monus_monus_of_le hcp
  have hE1 : Γ ⊢[PRAAx] le one E := exponent_block_positive g₁ F L₁ x
  have hpred : Γ ⊢[PRAAx] le (pred E) E := le_congr (.eqRefl _) (succ_pred hE1) (le_succ_self (pred E))
  exact le_congr (congrAdd hc.eqSymm (.eqRefl _)) (.eqRefl _) (le_trans (add_le_add_left cg hpred) key)

/-- **The anchor guard** `2^(E-1) b ≤ b + o ≤ 2 · 2^(E-1) b`. -/
theorem clock_anchor_room (g : Grid) (s₀ : Inputs) (F : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] anchorRoom (clockGrid g s₀ F) (clockAnchor g s₀ F) x :=
  frozen_anchor_room (orderGrid g F) (clockInputs g s₀ F) F (oneFloor g (clockInputs g s₀ F) F) x

/-! ### The windows lie inside the one-block window -/

/-- **The anchored window of every argument floor `A ≤ F(x)` lies inside the one-block window.** -/
theorem anchored_window_top (g : Grid) (s₀ : Inputs) (F : PTm 1) (A x : PTm n)
    (hA : Γ ⊢[PRAAx] le A (scalarAt F x)) :
    Γ ⊢[PRAAx] le (windowAt (anchoredStage (clockGrid g s₀ F) (clockAnchor g s₀ F)) A x)
      (oneWindow g (clockInputs g s₀ F) F x) := by
  let s₁ := clockInputs g s₀ F
  let g₁ := orderGrid g F
  let L₁ := oneFloor g s₁ F
  let G₀ := clockGrid g s₀ F
  let R₀ := clockAnchor g s₀ F
  let c := scalarAt G₀.gridClock x
  let E := scalarAt (scaleExponent g₁) x*scalarAt (blockNumber g₁ F L₁) x
  let D := baseDoublings g₁ (scalarAt F x) x
  let dA := baseDoublings (anchorGrid G₀ R₀) A x
  have hd : Γ ⊢[PRAAx] ActualScheduleWindow.doublings (anchoredStage G₀ R₀) A x ≐ dA := doublings_stage _ A x
  have hmono : Γ ⊢[PRAAx] le dA D := base_doublings_mono (anchorGrid G₀ R₀) A (scalarAt F x) x hA
  have hR : scalarAt R₀ x = pred E := frozen_anchor_at g₁ F L₁ x
  have hb : Γ ⊢[PRAAx] nodeDen (anchoredStage G₀ R₀) (pairT zero x) ≐ pw two (c+pred E) := by
    have h := node_den_stage (Γ := Γ) (anchorGrid G₀ R₀) zero x
    rw [anchor_den_at, hR] at h
    exact h
  have hE1 : Γ ⊢[PRAAx] le one E := exponent_block_positive g₁ F L₁ x
  have hpred : Γ ⊢[PRAAx] le (pred E) E := le_congr (.eqRefl _) (succ_pred hE1) (le_succ_self (pred E))
  have h1 : Γ ⊢[PRAAx] le (pw two dA) (pw two D) := pw_le_pw_exp Common.one_le_two hmono
  have h2 : Γ ⊢[PRAAx] le (pw two (c+pred E)) (pw two E*pw two c) :=
    le_congr (.eqRefl _) ((pw_add two c E).eqTrans (mul_comm _ _))
      (pw_le_pw_exp Common.one_le_two (add_le_add_left c hpred))
  have hN : Γ ⊢[PRAAx] scalarAt (oneRep g s₁ F) x ≐ pw two E := representative_eq g₁ F L₁ x
  show Γ ⊢[PRAAx] le (pw two (ActualScheduleWindow.doublings (anchoredStage G₀ R₀) A x)*
      nodeDen (anchoredStage G₀ R₀) (pairT zero x)) (pw two D*(scalarAt (oneRep g s₁ F) x*pw two c))
  exact le_congr (congrMul (congrAp2 powF hd (.eqRefl two)) hb).eqSymm
    (congrMul (.eqRefl _) (congrMul hN.eqSymm (.eqRefl _)))
    (le_trans (mul_le_mul_right _ h1) (mul_le_mul_left _ h2))

/-- **The unanchored window of every argument floor `A ≤ F(x)` lies inside the one-block window.** -/
theorem first_window_top (g : Grid) (s₀ : Inputs) (F : PTm 1) (A x : PTm n)
    (hA : Γ ⊢[PRAAx] le A (scalarAt F x)) :
    Γ ⊢[PRAAx] le (firstWindow (clockGrid g s₀ F) A x) (oneWindow g (clockInputs g s₀ F) F x) := by
  let s₁ := clockInputs g s₀ F
  let G₀ := clockGrid g s₀ F
  let b := nodeDen G₀ x
  let N := scalarAt (oneRep g s₁ F) x
  let D := baseDoublings (orderGrid g F) (scalarAt F x) x
  have h1 : Γ ⊢[PRAAx] le (pw two (baseDoublings G₀ A x)) (pw two D) :=
    pw_le_pw_exp Common.one_le_two (base_doublings_mono G₀ A (scalarAt F x) x hA)
  have hN : Γ ⊢[PRAAx] le one N := le_trans Common.one_le_two (rep_two g s₁ F x)
  have hb : Γ ⊢[PRAAx] le b (N*b) := le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hN)
  show Γ ⊢[PRAAx] le (pw two (baseDoublings G₀ A x)*b) (pw two D*(N*b))
  exact le_trans (mul_le_mul_right b h1) (mul_le_mul_left _ hb)

/-- **The horizon guard of the base grid** at every argument floor `A ≤ F(x)`. -/
theorem clock_grid_room (g : Grid) (s₀ : Inputs) (F : PTm 1) (A x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x)) (hA : Γ ⊢[PRAAx] le A (scalarAt F x)) :
    Γ ⊢[PRAAx] gridRoom (clockGrid g s₀ F) A x := by
  let s₁ := clockInputs g s₀ F
  let G₀ := clockGrid g s₀ F
  let X := pw two (baseDoublings G₀ A x)
  let b := nodeDen G₀ x
  let m := meshScale G₀ x
  let W := oneWindow g s₁ F x
  have fw : Γ ⊢[PRAAx] le (X*b) W := first_window_top g s₀ F A x hA
  have big : Γ ⊢[PRAAx] le (two*((X*b)*m)) (two*(W*m)) := mul_le_mul_left two (mul_le_mul_right m fw)
  have e : Γ ⊢[PRAAx] two*((X*b)*m) ≐ two*(X*(b*m)) := by ipra_ring
  exact .andI hu (le_trans (le_congr e (.eqRefl _) big) (one_room g s₁ F x))

#print axioms log_min_le
#print axioms clock_room
#print axioms clock_anchor_room
#print axioms anchored_window_top
#print axioms first_window_top
#print axioms clock_grid_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockJoinClock
