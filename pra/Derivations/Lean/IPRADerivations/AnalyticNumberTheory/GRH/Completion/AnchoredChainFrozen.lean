import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContinuationAssemblyInputs

/-!
# The anchor of the frozen block grid

The frozen block grid of the density chain (`BlockGridChoice.frozenGrid g s₀ F L`, in particular
`BlockNodesPole.nodesGrid`) has the dyadic clock `c`, the denominator `b = 2^c`, the
representative cutoff `n₀ = 2^E`, `E = e M ≥ 2` (`e` the scale exponent, `M` the block number), and
the offset `o = b (n₀ ∸ 2)`: its first node is `b + o = b (n₀ - 1)`, i.e. the real point `n₀ - 1`.
The offset guard `o ≤ b` of the continuation chain is false there
(`ContinuationAssemblyInputs.nodes_offset_room_false`).

Proved here:

* `frozen_anchor_room`: for the anchor exponent `r = E - 1` (`frozenAnchor`, the program
  `pred (e M)`) the anchor `2^r b = b n₀/2` satisfies `anchorRoom`:
  `2^r b ≤ b (n₀ - 1) ≤ 2 · 2^r b`. So the guard that replaces `offsetRoom` on the anchored stage
  family (`AnchoredChainArguments.half_bounded_anchored`, `AnchoredChainStage.anchored_stage_exp_of_log`)
  holds on the grid of the density chain, with no hypothesis;
* `nodes_anchor_room`: the same statement for `nodesGrid g s₀ cap extra T P`.

Not proved here: the clock guard `clockRoom` (`c + E - 1 ≤ p`, `p` the frozen log clock) of the
anchored grid on the frozen grid; it is not known to hold or to fail.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchoredChainFrozen

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleWindow (succ_pred)
open BlockGridChoice (blockNumber block_number_at exponent_two frozenGrid offset_at representative
  representative_at scaleExponent)
open BlockNodesGuard (blockFloor demandProgram)
open BlockNodesPole (nodesGrid)
open AnchoredChainGrid (anchorRoom)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The anchor exponent of the frozen grid: `e M - 1`, one doubling below the representative
cutoff `n₀ = 2^(e M)`. -/
def frozenAnchor (g : Grid) (F L : PTm 1) : PTm 1 := pred (scaleExponent g*blockNumber g F L)

theorem frozen_anchor_at (g : Grid) (F L : PTm 1) (x : PTm n) :
    scalarAt (frozenAnchor g F L) x = pred (scalarAt (scaleExponent g) x*scalarAt (blockNumber g F L) x) := by
  simp [frozenAnchor, scalarAt]

/-- `P Q ≤ P m + P ≤ 2 (P Q)` when `2 + m = Q · 2` and `1 ≤ Q`. -/
theorem anchor_arith (P Q m : PTm n) (e : Γ ⊢[PRAAx] two+m ≐ Q*two) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (P*Q) (P*m+P) ⋏ le (P*m+P) (two*(P*Q)) := by
  have s1 : Γ ⊢[PRAAx] le (Q+one) (Q+Q) := add_le_add_left Q hQ
  have s2 : Γ ⊢[PRAAx] Q+Q ≐ (m+one)+one := (by ipra_ring : Γ ⊢[PRAAx] Q+Q ≐ Q*two).eqTrans
    (e.eqSymm.eqTrans (by ipra_ring))
  have hQm : Γ ⊢[PRAAx] le Q (m+one) := le_of_add_le_add_right (le_congr (.eqRefl _) s2 s1)
  have lower : Γ ⊢[PRAAx] le (P*Q) (P*m+P) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left P hQm)
  have t1 : Γ ⊢[PRAAx] le (P*m+P) (P*m+(P+P)) := add_le_add_left (P*m) (le_add_right P P)
  have t2 : Γ ⊢[PRAAx] P*m+(P+P) ≐ two*(P*Q) :=
    (by ipra_ring : Γ ⊢[PRAAx] P*m+(P+P) ≐ P*(two+m)).eqTrans
      ((congrMul (.eqRefl P) e).eqTrans (by ipra_ring))
  exact .andI lower (le_congr (.eqRefl _) t2 t1)

/-- **The anchor room of the frozen block grid** for the anchor exponent `e M - 1`. -/
theorem frozen_anchor_room (g : Grid) (s₀ : Inputs) (F L : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] anchorRoom (frozenGrid g s₀ F L) (frozenAnchor g F L) x := by
  let c := scalarAt (frozenGrid g s₀ F L).gridClock x
  let E := scalarAt (scaleExponent g) x*scalarAt (blockNumber g F L) x
  let E' := pred E
  let P := pw two c
  let Q := pw two E'
  let n₀ := scalarAt (representative g F L) x
  let m := monus n₀ two
  have hE2 : Γ ⊢[PRAAx] le two (scalarAt (scaleExponent g) x) := exponent_two g x
  have hM : Γ ⊢[PRAAx] le one (scalarAt (blockNumber g F L) x) := by
    rw [block_number_at]; exact Common.one_le_succ _
  have hexp : Γ ⊢[PRAAx] le two (scalarAt (scaleExponent g) x*scalarAt (blockNumber g F L) x) := by
    ipra_le sl hE2*𝔞 (scalarAt (blockNumber g F L) x)+2*sl hM
  have hE : Γ ⊢[PRAAx] le one E := le_trans Common.one_le_two hexp
  have hsucc : Γ ⊢[PRAAx] succ E' ≐ E := succ_pred hE
  have hn₀ : Γ ⊢[PRAAx] n₀ ≐ Q*two := by
    show Γ ⊢[PRAAx] scalarAt (representative g F L) x ≐ Q*two
    rw [representative_at]
    exact (congrAp2 powF hsucc.eqSymm (.eqRefl two)).eqTrans (pw_succ two E')
  have hQ : Γ ⊢[PRAAx] le one Q := unit_positive _
  have h2 : Γ ⊢[PRAAx] le two n₀ :=
    le_congr (by ipra_ring) hn₀.eqSymm (mul_le_mul_right two hQ)
  have e : Γ ⊢[PRAAx] two+m ≐ Q*two := (eq_add_of_le h2).eqSymm.eqTrans hn₀
  have arith := anchor_arith P Q m e hQ
  have hpow : Γ ⊢[PRAAx] pw two (c+E') ≐ P*Q := pw_add two c E'
  unfold anchorRoom
  rw [offset_at, frozen_anchor_at]
  exact .andI (le_congr hpow.eqSymm (.eqRefl _) arith.andE₁)
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) hpow.eqSymm) arith.andE₂)

/-- **The anchor room of the grid of the density chain.** -/
theorem nodes_anchor_room (g : Grid) (s₀ : Inputs) (cap : PTm 2) (extra : PTm 3) (T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] anchorRoom (nodesGrid g s₀ cap extra T P)
      (frozenAnchor g (demandProgram cap extra T P) (blockFloor g s₀)) x :=
  frozen_anchor_room g s₀ (demandProgram cap extra T P) (blockFloor g s₀) x

#print axioms frozen_anchor_room
#print axioms nodes_anchor_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchoredChainFrozen
