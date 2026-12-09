import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapPaid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoReach
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesClocks

/-!
# The decaying kernel bound on the anchored stage zero, and the kernel clock that pays it

Notation of `KernelCapWindow`: the kernel of the grid `g` at the node `i` and the datum `x` is the
representative sample `κ_i = sample_rep(q, a_i, b, J, W)` with the node `a_i = b + o + i` over the
dyadic denominator `b`, the kernel exponent `J/W` and the kernel clock `q`; `cost_i` is
`nodeCost g i x = powerCost(a_i, b, J, 2W)`.

## The decay guard

The **decay cost** of the node is `cost_i · a_i^J` (`decayCost`), and the **decay guard** on the
window `M` (`decayGuard g M x`) is

  `cost_i · a_i^J ≤ 2^q · b^J`   for every `i < M`,

the relative guard of `DecayCapSample` (the sampling error is at most the target `(b/a_i)^J`).
Under it, for every `m` with `m · 2W ≤ J`, `κ_i ≤ (2 b^m)²/(a_i^m)²` (`node_decay`).

On the anchored stage zero `joinStage G s₀ c T P` at `(0, x)` the kernel exponent is
`J₀/W₀ = T u` (`JoinNoGoReach.join_initial_exponent`, `W₀ = w · 2v`), so the condition
`m · 2W₀ ≤ J₀` is the **margin** `2m ≤ T u` (`stage_margin`), and `stage_node_decay` gives the
decay at every node of the window under the guard.

## The payment

The consumer of the stage-zero germ (`InitialGermJoin.join_zero_germ_inputs`) reads the grid
`joinStage (kernelGrid g c T P) (logInputs g s₀ c T P) c T P` (`payStage g s₀ c T P`) on the window
`N₀ = stageWindow (kernelGrid g c T P) (logInputs g s₀ c T P) c T P x` (`payWindow`). As in
`KernelCapPaid`, no program of the construction except the kernel itself reads the kernel clock, so

  `S(x) = ∑_(i<N₀(x)) cost_i · a_i^J`        (`decaySum`, a program `decayRaise` of the datum)

is computed from `g`, and the grid `decayGrid g s₀ c T P = g` with
`kernelClock := kernelClock(g) + decayRaise` has, after `kernelGrid`/`logInputs`, the same nodes,
exponent, window and decay costs, and a kernel clock `≥ S`. Since `cost_i a_i^J ≤ S < 2^S` and
`b^J ≥ 1`, the guard is paid.

Proved here, as object derivations for free terms:

* `node_decay`: one node of any grid, under `W ≥ 1`, `m · 2W ≤ J` and the decay guard at the node;
* `stage_margin`: `m · 2W₀ ≤ J₀` on the anchored stage zero from `2m ≤ T u`;
* `stage_node_decay`: the decay at a node of the anchored stage zero from `w ≥ 1`, `v ≥ 1`, the
  margin and the guard at the node;
* `decay_node_paid`, `decay_guard_paid`: **the decay guard of `payStage (decayGrid g s₀ c T P)` on
  its window, with no hypothesis**;
* `margin_of_stages`: the margin `2(32u + 2) ≤ T u` used for the radius-32 cap holds when
  `T ≥ 68` and `u ≥ 1` (so it is satisfiable on the join grid; the mass needs only `4 ≤ T u`).

Not proved here: `w ≥ 1`, `v ≥ 1` and the margin are explicit hypotheses of `stage_node_decay`;
the decay guard is an explicit hypothesis of `node_decay`/`stage_node_decay` (discharged for the
raised grid by `decay_guard_paid`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel)
open PrimeRemainderPositiveLaplaceRationalExponential (powerCost)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open OneBlockJoin (joinStage)
open OneBlockNodesClocks (kernelGrid logInputs kernelRaise)
open DensityUpperJoin (stageWindow)
open KernelCapWindow (nodeCost subst_nodeCost stage_kernel_den)
open KernelCapPaid (subst_stageWindow)
open JoinNoGoReach (join_initial_exponent join_kernel_denominator)
open DecayCapSample (sample_decay)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The guard -/

/-- **The decay cost** `cost_i · a_i^J` of the node `i`. -/
def decayCost (g : Grid) (i x : PTm n) : PTm n :=
  nodeCost g i x*pw (nodeNum g i x) (scalarAt g.kernelNumerator x)
ipra_subst decayCost [subst_nodeCost, nodeNum, nodeDen, subst_scalarAt]

/-- The right side `2^q · b^J` of the decay guard. -/
def decayRoom (g : Grid) (x : PTm n) : PTm n :=
  unit (scalarAt g.kernelClock x)*pw (nodeDen g x) (scalarAt g.kernelNumerator x)
ipra_subst decayRoom [nodeDen, subst_scalarAt]

/-- **The decay guard** on the window `M`: `cost_i · a_i^J ≤ 2^q · b^J` for every `i < M`. -/
def decayGuard (g : Grid) (M x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ le (decayCost g (var 0) (Syn.shift x)) (decayRoom g (Syn.shift x)))

/-- **One node**: `κ_i ≤ (2 b^m)²/(a_i^m)²` under `W ≥ 1`, `m · 2W ≤ J` and the decay guard. -/
theorem node_decay (g : Grid) (i x m : PTm n) (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hm : Γ ⊢[PRAAx] le (m*(two*scalarAt g.kernelDenominator x)) (scalarAt g.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost g i x) (decayRoom g x)) :
    Γ ⊢[PRAAx] bounded (kernel g i x) ((two*pw (nodeDen g x) m)*(two*pw (nodeDen g x) m))
      (pw (nodeNum g i x) m*pw (nodeNum g i x) m) :=
  sample_decay (scalarAt g.kernelClock x) (nodeNum g i x) (nodeDen g x) (scalarAt g.kernelNumerator x)
    (scalarAt g.kernelDenominator x) m (le_trans (unit_positive _) (le_add_right _ _)) (unit_positive _)
    (le_add_right _ _) hw hm guard

/-! ### The anchored stage zero -/

/-- **The margin**: `m · 2W₀ ≤ J₀` on the anchored stage zero from `2m ≤ T u`. -/
theorem stage_margin (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x m : PTm n)
    (margin : Γ ⊢[PRAAx] le (two*m) (scalarAt T x*scalarAt G.shiftNumerator x)) :
    Γ ⊢[PRAAx] le (m*(two*scalarAt (joinStage G s₀ c T P).kernelDenominator (pairT zero x)))
      (scalarAt (joinStage G s₀ c T P).kernelNumerator (pairT zero x)) := by
  let W := scalarAt G.kernelDenominator x*(two*scalarAt G.shiftDenominator x)
  have eW := join_kernel_denominator (Γ := Γ) G s₀ c T P zero x
  have eJ := join_initial_exponent (Γ := Γ) G s₀ c T P x
  have h : Γ ⊢[PRAAx] le (m*(two*W)) ((scalarAt T x*scalarAt G.shiftNumerator x)*W) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right W margin)
  exact le_congr (congrMul (.eqRefl m) (congrMul (.eqRefl two) eW.eqSymm)) eJ.eqSymm h

/-- **The decay at a node of the anchored stage zero** from `w ≥ 1`, `v ≥ 1`, the margin
`2m ≤ T u` and the decay guard at the node. -/
theorem stage_node_decay (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x m : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*m) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (joinStage G s₀ c T P) i (pairT zero x))
      (decayRoom (joinStage G s₀ c T P) (pairT zero x))) :
    Γ ⊢[PRAAx] bounded (kernel (joinStage G s₀ c T P) i (pairT zero x))
      ((two*pw (nodeDen (joinStage G s₀ c T P) (pairT zero x)) m)*
        (two*pw (nodeDen (joinStage G s₀ c T P) (pairT zero x)) m))
      (pw (nodeNum (joinStage G s₀ c T P) i (pairT zero x)) m*pw (nodeNum (joinStage G s₀ c T P) i (pairT zero x)) m) :=
  node_decay _ i _ m (stage_kernel_den G s₀ c T P x hw hv) (stage_margin G s₀ c T P x m margin) guard

/-- **The margin is satisfiable on the join grid**: `T ≥ 68` and `u ≥ 1` give `2(32u + 2) ≤ T u`. -/
theorem margin_of_stages (Tx u : PTm n) (hT : Γ ⊢[PRAAx] le (num 68) Tx) (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le (two*(num 32*u+two)) (Tx*u) := by
  ipra_le sl hT*𝔞 u+4*sl hu

/-! ### The payment -/

/-- The anchored stage zero read by the consumer of the stage-zero germ. -/
abbrev payStage (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  joinStage (kernelGrid g c T P) (logInputs g s₀ c T P) c T P

/-- The window of the stage zero read by the consumer. -/
abbrev payWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  stageWindow (kernelGrid g c T P) (logInputs g s₀ c T P) c T P x

/-- The decay cost of the node `var 0` of the consumer stage at the datum `var 1`. -/
def decayBody (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  decayCost (payStage g s₀ c T P) (var 0) (pairT zero (var 1))

/-- The decay cost sum `S(x) = ∑_(i<N₀(x)) cost_i a_i^J`. -/
def decaySum (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  ap2 (sumF (decayBody g s₀ c T P)) (payWindow g s₀ c T P x) x

/-- The decay cost sum as a program of the datum. -/
def decayRaise (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 := decaySum g s₀ c T P (var 0)

/-- **The grid with the kernel clock raised by the decay cost sum.** -/
def decayGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  { g with kernelClock := g.kernelClock+decayRaise g s₀ c T P }

theorem decay_body_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    inst2 (decayBody g s₀ c T P) i x = decayCost (payStage g s₀ c T P) i (pairT zero x) := by
  simp [decayBody, inst2]

theorem decay_raise_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    scalarAt (decayRaise g s₀ c T P) x = decaySum g s₀ c T P x := by
  show Syn.subst (fun _ => x) (decaySum g s₀ c T P (var 0)) = _
  simp only [decaySum, subst_ap2, subst_stageWindow, Syn.subst_var]

/-- **One node**: the decay guard of the raised consumer stage at a node `i < N₀`. -/
theorem decay_node_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (payWindow g s₀ c T P x)) :
    Γ ⊢[PRAAx] le (decayCost (payStage (decayGrid g s₀ c T P) s₀ c T P) i (pairT zero x))
      (decayRoom (payStage (decayGrid g s₀ c T P) s₀ c T P) (pairT zero x)) := by
  let S := decaySum g s₀ c T P x
  let q := scalarAt g.kernelClock x
  let kr := scalarAt (kernelRaise (decayGrid g s₀ c T P) c T P) x
  have h1 : Γ ⊢[PRAAx] le (decayCost (payStage g s₀ c T P) i (pairT zero x)) S := by
    have h := term_le_sum (decayBody g s₀ c T P) (x := x) hi
    rw [decay_body_at] at h
    exact h
  have h2 : Γ ⊢[PRAAx] le S (unit (q+S+kr)) :=
    le_trans (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _))
      (GaussianExponentialReference.unit_monotone (by ipra_le 𝔞 q+𝔞 kr))
  have eq : scalarAt ((g.kernelClock+decayRaise g s₀ c T P)+kernelRaise (decayGrid g s₀ c T P) c T P) x =
      scalarAt g.kernelClock x+decaySum g s₀ c T P x+scalarAt (kernelRaise (decayGrid g s₀ c T P) c T P) x := by
    rw [← decay_raise_at]
    simp only [scalarAt, PTm.subst_add]
  have e : Γ ⊢[PRAAx] scalarAt (payStage (decayGrid g s₀ c T P) s₀ c T P).kernelClock (pairT zero x) ≐
      scalarAt ((g.kernelClock+decayRaise g s₀ c T P)+kernelRaise (decayGrid g s₀ c T P) c T P) x :=
    ActualScheduleFamily.at_stage _ zero x
  rw [eq] at e
  have h3 : Γ ⊢[PRAAx] le (decayCost (payStage (decayGrid g s₀ c T P) s₀ c T P) i (pairT zero x)) S := h1
  have hbJ : Γ ⊢[PRAAx] le one (pw (nodeDen (payStage (decayGrid g s₀ c T P) s₀ c T P) (pairT zero x))
      (scalarAt (payStage (decayGrid g s₀ c T P) s₀ c T P).kernelNumerator (pairT zero x))) :=
    pw_one_le (unit_positive _) _
  have h4 : Γ ⊢[PRAAx] le S (unit (scalarAt (payStage (decayGrid g s₀ c T P) s₀ c T P).kernelClock (pairT zero x))) :=
    le_trans h2 (GaussianExponentialReference.unit_monotone (le_congr (.eqRefl _) e.eqSymm (le_refl _)))
  unfold decayRoom
  exact le_trans h3 (le_trans h4 (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hbJ)))

/-- **The decay guard is paid** on the window of the raised consumer stage. -/
theorem decay_guard_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] decayGuard (payStage (decayGrid g s₀ c T P) s₀ c T P) (payWindow (decayGrid g s₀ c T P) s₀ c T P x)
      (pairT zero x) := by
  show Γ ⊢[PRAAx] decayGuard (payStage (decayGrid g s₀ c T P) s₀ c T P) (payWindow g s₀ c T P x) (pairT zero x)
  unfold decayGuard
  refine .allI (.impI ?_)
  have hi : (lt (var 0) (Syn.shift (payWindow g s₀ c T P x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (payWindow g s₀ c T P (Syn.shift x)) := by
    have e : (Syn.shift (payWindow g s₀ c T P x) : PTm (n+1)) = payWindow g s₀ c T P (Syn.shift x) := by
      simp only [Syn.shift, subst_stageWindow]
    rw [← e]
    exact Prf.hyp0
  have h := decay_node_paid g s₀ c T P (var 0) (Syn.shift x) hi
  have e2 : (Syn.shift (pairT zero x) : PTm (n+1)) = pairT zero (Syn.shift x) := by simp [Syn.shift]
  rw [e2]
  exact h

#print axioms node_decay
#print axioms stage_node_decay
#print axioms margin_of_stages
#print axioms decay_node_paid
#print axioms decay_guard_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapWindow
