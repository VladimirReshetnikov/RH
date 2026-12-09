import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockNodesGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SubstPairLemmas
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainGrid

/-!
# Positivity of the node-source quadrature on a multi-block window with a fixed anchor

Notation of `NodeSourceDensity`: for a density grid `gd`, a kernel grid `gk`, a configuration `S`
and an exponent program `t` of the packed input, `nodeWeightBody gd gk S t` is the quadrature whose
density at node `i` reads the source configured for the node's own cutoff `k_i`. Here
`S = liftInputs s₀` (the configuration `s₀` of the datum, read at the second coordinate of the packed
input) and `t = lift (j + 1)` with `j = nearOrder(gd)` FIXED: the near order is a program of the
datum alone and does not depend on a demand or on the window (`nodeWeights gd gk s₀`).

## Why no block and no cap

The near rows of a grid (`nearRows`) need, at every node, the near bound of the ONE source of the
grid; the cofinal bound supplies the bound of the source configured for `k_i`, so a grid needs either
agreement (one scale block, `NearRowsBlockGrid`) or retiming. The node-source density reads, at node
`i`, exactly the source of the cofinal bound at `(k_i, x)`: the moving bound is used as it stands.
Its cutoff field is `k_i` itself, so the cap `k_i ≤ cutoff(x)` of a grid disappears as well. The
window may cross any number of scale blocks.

## Results (arbitrary terms, arbitrary context)

* `node_ready_at`: per-node readiness at every node, from `v(x) ≤ logMin(s₀)(x)` (the dyadic clock is
  below the log floor of the configuration, which every later log clock contains) and
  `1 ≤ q(s₀)(x)`; the exponent identity `t(k_i, x) = j + 1` holds by reading the lift;
* `node_guard_fixed`: the guard of the cofinal bound (`BlockNodesGuard.cofinalGuard`, order `j + 1`)
  at the packed input of a node, from the source guards of `s₀` at `x`, the **anchor floor**
  `L(x) ≤ k_0` (`L = blockFloor gd s₀` the cutoff floor of the cofinal bound at the fixed order
  `j + 1`), `1 ≤ M` and the scalar inequality at the node;
* `node_power_fixed`: the cofinal near bound of the moving source at `(k_i, x)`;
* `node_positive_window`: **positivity of the node-source weights and of the arguments of `gk` on
  every window `N`** from the source guards, the anchor floor, the clock floor, `1 ≤ v'(gk)` and the
  two node-wise guards `unitAtNodes`, `scalar` (no cap, no block guard, no retiming);
* `fixedAnchor`, `fixedGrid`, `fixed_first_cutoff`, `fixed_floor`: a concrete anchor
  `n₀ = L + 2` independent of any demand, the grid `gd` with the offset `2^v (n₀ ∸ 2)` (first node
  cutoff `n₀`), and the anchor floor for it;
* `fixed_positive_doublings`: positivity on the window `N = 2^D · n₀ · b` (node cutoffs from `n₀` to
  `n₀ + 2^D n₀`) for an ARBITRARY number of doublings `D`, with `n₀` independent of `D`.

Not proved here (explicit hypotheses): the two source guards `srcF`, `srcG` of `s₀` at `x`; the clock
floor `v(x) ≤ logMin(s₀)(x)`; `1 ≤ v'(gk)(x)`; and at the packed input of every node of the window:
`1 ≤ M` (`unitAtNodes`) and the scalar inequality `scalarAtCutoff` of the cofinal bound at the order
`j + 1` (`scalar`). The scalar inequality is the open analytic input of the near bound, as in
`OneBlockRows`; it is now needed at a fixed order on cutoffs above a fixed floor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeSourceWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positiveTerms)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff nodeDen argumentBody argument_body_at)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsCofinal (cutoffCoordinate guardRows movingPower moving_power_at scalarAtCutoff)
open NearRowsNodes (integer_cutoff_mono subst_integerCutoff)
open NearRowsBlockGrid (blockOrder cutoff_coordinate_at lift liftInputs)
open BlockNodesLift (floor_at_packed source_at_packed subst_source)
open BlockNodesGuard (blockFloor cofinalGuard)
open SubstPairLemmas (subst_pair_scale_floor)
open AnchoredChainGrid (argument_positive_row)
open NodeSourceDensity (nodeReady nodeWeightBody log_floor node_weight_positive node_weight_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The node-source weights at the fixed order `j + 1 = nearOrder(gd) + 1`. -/
abbrev nodeWeights (gd gk : Grid) (s₀ : Inputs) : PTm 2 :=
  nodeWeightBody gd gk (liftInputs s₀) (lift (blockOrder gd))

/-! ### Readiness and the near bound at one node -/

/-- **Per-node readiness at every node**, from the clock floor and the positivity of the modulus. -/
theorem node_ready_at (gd : Grid) (s₀ : Inputs) (i x : PTm n)
    (clock : Γ ⊢[PRAAx] le (scalarAt gd.gridClock x) (scalarAt s₀.logMin x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x)) :
    Γ ⊢[PRAAx] nodeReady gd (liftInputs s₀) (lift (blockOrder gd)) i x := by
  let k := integerCutoff gd i x
  have floor : Γ ⊢[PRAAx] le (scalarAt s₀.logMin x) (scalarAt (lift s₀.logMin) (pairT k x)) :=
    le_congr (.eqRefl _) (at_cutoff_field s₀.logMin k x).eqSymm (le_refl _)
  have log := log_floor (Γ := Γ) (liftInputs s₀) (lift (blockOrder gd)) (pairT k x)
  have modulus : Γ ⊢[PRAAx] le one (scalarAt (lift s₀.leftModulus) (pairT k x)) :=
    le_congr (.eqRefl one) (at_cutoff_field s₀.leftModulus k x).eqSymm hq
  have read : scalarAt (blockOrder gd) x = succ (scalarAt gd.nearOrder x) := by
    simp only [blockOrder, scalarAt, PTm.subst_succ]
  have order : Γ ⊢[PRAAx] scalarAt (lift (blockOrder gd)) (pairT k x) ≐ scalarAt (blockOrder gd) x :=
    at_cutoff_field (blockOrder gd) k x
  rw [read] at order
  exact .andI (le_trans clock (le_trans floor log)) (.andI modulus order)

/-- **The guard of the cofinal bound at a node above a fixed floor.** -/
theorem node_guard_fixed (gd : Grid) (s₀ : Inputs) (M : PTm 1) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor gd s₀) x) (integerCutoff gd zero x))
    (hM : Γ ⊢[PRAAx] (le one M).subst (fun _ => pairT (integerCutoff gd i x) x))
    (scalar : Γ ⊢[PRAAx] (scalarAtCutoff (liftInputs s₀) (lift (blockOrder gd)) M).subst
      (fun _ => pairT (integerCutoff gd i x) x)) :
    Γ ⊢[PRAAx] (cofinalGuard gd s₀ M).subst (fun _ => pairT (integerCutoff gd i x) x) := by
  let k := integerCutoff gd i x
  have large' : Γ ⊢[PRAAx]
      (le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder gd))) cutoffCoordinate).subst
        (fun _ => pairT k x) := by
    simpa only [subst_le, scalarAt] using
      le_congr (floor_at_packed subst_pair_scale_floor s₀ (blockOrder gd) k x).eqSymm
        (cutoff_coordinate_at k x).eqSymm (le_trans floor (integer_cutoff_mono gd zero i x (zero_le i)))
  exact .andI (source_at_packed s₀.leftModulus s₀.twist k x srcF)
    (.andI (source_at_packed s₀.rightModulus s₀.twist k x srcG) (.andI large' (.andI hM scalar)))

/-- **The cofinal near bound at a node above a fixed floor.** -/
theorem node_power_fixed (gd : Grid) (s₀ : Inputs) (M : PTm 1) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor gd s₀) x) (integerCutoff gd zero x))
    (hM : Γ ⊢[PRAAx] (le one M).subst (fun _ => pairT (integerCutoff gd i x) x))
    (scalar : Γ ⊢[PRAAx] (scalarAtCutoff (liftInputs s₀) (lift (blockOrder gd)) M).subst
      (fun _ => pairT (integerCutoff gd i x) x)) :
    Γ ⊢[PRAAx] movingPower (liftInputs s₀) (lift (blockOrder gd)) (integerCutoff gd i x) x := by
  have all : [cofinalGuard gd s₀ M] ⊢[PRAAx]
      (source (liftInputs s₀).leftModulus (liftInputs s₀).twist ⋏
        source (liftInputs s₀).rightModulus (liftInputs s₀).twist ⋏
        le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder gd))) cutoffCoordinate ⋏
        le one M ⋏ scalarAtCutoff (liftInputs s₀) (lift (blockOrder gd)) M) := Prf.hyp0
  exact moving_power_at (liftInputs s₀) (lift (blockOrder gd)) M (cofinalGuard gd s₀ M)
    all.andE₁ all.andE₂.andE₁ all.andE₂.andE₂.andE₁ all.andE₂.andE₂.andE₂.andE₁ all.andE₂.andE₂.andE₂.andE₂
    (integerCutoff gd i x) x (node_guard_fixed gd s₀ M i x srcF srcG floor hM scalar)

/-! ### The window -/

/-- **Positivity of the node-source quadrature on every window above a fixed floor.** -/
theorem node_positive_window (gd gk : Grid) (s₀ : Inputs) (M : PTm 1) (N x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor gd s₀) x) (integerCutoff gd zero x))
    (clock : Γ ⊢[PRAAx] le (scalarAt gd.gridClock x) (scalarAt s₀.logMin x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows gd (le one M) N x)
    (scalar : Γ ⊢[PRAAx] guardRows gd (scalarAtCutoff (liftInputs s₀) (lift (blockOrder gd)) M) N x) :
    Γ ⊢[PRAAx] positiveTerms (nodeWeights gd gk s₀) N x ⋏ positiveTerms (argumentBody gk) N x := by
  have hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x) := srcF.andE₁
  refine .andI ?_ ?_
  · unfold positiveTerms
    ipra_enter [hi] with [srcF, srcG, floor, clock, hq]
      using [subst_source, subst_scalarAt, subst_integerCutoff, PTm.subst_zero]
    rw [node_weight_body_at]
    exact node_weight_positive gd gk _ _ (var 0) _ (node_ready_at gd s₀ (var 0) _ clock hq)
      (node_power_fixed gd s₀ M (var 0) _ srcF srcG floor (unitAtNodes.allOpen.wk.impE hi)
        (scalar.allOpen.wk.impE hi))
  · unfold positiveTerms
    ipra_enter [hi] with [hv] using [subst_scalarAt]
    rw [argument_body_at]
    exact argument_positive_row gk (var 0) _ hv

/-! ### A concrete fixed anchor -/

/-- The anchor cutoff `n₀ = L + 2`, `L` the cutoff floor of the cofinal bound at the fixed order. -/
def fixedAnchor (g : Grid) (s₀ : Inputs) : PTm 1 := succ (succ (blockFloor g s₀))

/-- `g` with the offset `2^v (n₀ ∸ 2)`: its first node cutoff is `n₀`. -/
def fixedGrid (g : Grid) (s₀ : Inputs) : Grid :=
  { g with offset := pw two g.gridClock*monus (fixedAnchor g s₀) two }

theorem fixed_anchor_at (g : Grid) (s₀ : Inputs) (x : PTm n) :
    scalarAt (fixedAnchor g s₀) x = succ (succ (scalarAt (blockFloor g s₀) x)) := by
  simp only [fixedAnchor, scalarAt, PTm.subst_succ]

theorem fixed_offset_at (g : Grid) (s₀ : Inputs) (x : PTm n) :
    scalarAt (fixedGrid g s₀).offset x =
      pw two (scalarAt g.gridClock x)*monus (scalarAt (fixedAnchor g s₀) x) two := by
  show scalarAt (pw two g.gridClock*monus (fixedAnchor g s₀) two) x = _
  simp only [scalarAt, PTm.subst_mul, subst_ap2, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]

/-- **The first node cutoff of the fixed grid is the anchor `n₀`.** -/
theorem fixed_first_cutoff (g : Grid) (s₀ : Inputs) (x : PTm n) :
    Γ ⊢[PRAAx] integerCutoff (fixedGrid g s₀) zero x ≐ scalarAt (fixedAnchor g s₀) x := by
  let b : PTm n := pw two (scalarAt g.gridClock x)
  let N := scalarAt (fixedAnchor g s₀) x
  show Γ ⊢[PRAAx] succ (quo (b+(scalarAt (fixedGrid g s₀).offset x+zero)) b) ≐ N
  rw [fixed_offset_at]
  have q := Division.quo_eq_mul (Common.pos_of_one_le (pw_one_le Common.one_le_two _ : Γ ⊢[PRAAx] le one b))
    (by ipra_ring : Γ ⊢[PRAAx] b+(b*monus N two+zero) ≐ b*succ (monus N two))
  have big : Γ ⊢[PRAAx] le two N := by
    show Γ ⊢[PRAAx] le two (scalarAt (fixedAnchor g s₀) x)
    rw [fixed_anchor_at]
    exact le_congr (.eqRefl _) (by ipra_ring) (le_add_right two (scalarAt (blockFloor g s₀) x))
  exact (congrSucc q).eqTrans ((by ipra_ring : Γ ⊢[PRAAx] succ (succ (monus N two)) ≐ two+monus N two).eqTrans
    (eq_add_of_le big).eqSymm)

/-- **The anchor floor of the fixed grid**: `L(x) ≤ k_0 = L(x) + 2`. -/
theorem fixed_floor (g : Grid) (s₀ : Inputs) (x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (blockFloor (fixedGrid g s₀) s₀) x) (integerCutoff (fixedGrid g s₀) zero x) := by
  have e := fixed_first_cutoff (Γ := Γ) g s₀ x
  rw [fixed_anchor_at] at e
  have h : Γ ⊢[PRAAx] le (scalarAt (blockFloor g s₀) x) (succ (succ (scalarAt (blockFloor g s₀) x))) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_add_right (scalarAt (blockFloor g s₀) x) two)
  exact le_congr (.eqRefl _) e.eqSymm h

/-- **Positivity on `D` doublings of the fixed anchor.** The window `N = 2^D · n₀ · b` (node cutoffs
from `n₀` to `n₀ + 2^D n₀`), for an arbitrary number of doublings `D`; the anchor `n₀ = L + 2` and
the near order do not depend on `D`. -/
theorem fixed_positive_doublings (g gk : Grid) (s₀ : Inputs) (M : PTm 1) (D x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M)
      (pw two D*scalarAt (fixedAnchor g s₀) x*nodeDen g x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M)
      (pw two D*scalarAt (fixedAnchor g s₀) x*nodeDen g x) x) :
    Γ ⊢[PRAAx] positiveTerms (nodeWeights (fixedGrid g s₀) gk s₀) (pw two D*scalarAt (fixedAnchor g s₀) x*nodeDen g x) x ⋏
      positiveTerms (argumentBody gk) (pw two D*scalarAt (fixedAnchor g s₀) x*nodeDen g x) x :=
  node_positive_window (fixedGrid g s₀) gk s₀ M _ x srcF srcG (fixed_floor g s₀ x) clock hv unitAtNodes scalar

#print axioms node_ready_at
#print axioms node_guard_fixed
#print axioms node_power_fixed
#print axioms node_positive_window
#print axioms fixed_first_cutoff
#print axioms fixed_floor
#print axioms fixed_positive_doublings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeSourceWindow
