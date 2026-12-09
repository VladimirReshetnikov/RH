import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorTop
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapNode

/-!
# The decaying kernel bound on the free-numerator stage zero, and the kernel clock that pays it

Notation of `DecayCapWindow` and `DecayCapNode`, on the free grid of `FreeNumeratorGrid`: the base
grid `g` has the shift `u/v`, the kernel numerator `j` and denominator `w`; its anchored stage family
`freeStage g s₀ c T P` has at the stage zero `J₀ = j · 2v` over `W₀ = w · 2v`
(`FreeNumeratorGrid.free_initial_numerator`), i.e. the kernel exponent `σ₀ = j/w`.

## Where the saturated chain read `σ₀ = T u`

In the saturated chain the decay exponent `m` is admissible when `m · 2W₀ ≤ J₀`, and
`DecayCapWindow.stage_margin` derives this from `2m ≤ T u` through `J₀ = T u · W₀`
(`JoinNoGoReach.join_initial_exponent`). This is the only place where the decay guard, the mass
bound and the radius-32 cap read the kernel numerator: `node_decay` (the sample decay of one node) is
stated for an arbitrary grid, and everything downstream (`stage_node_decay`, `stage_weight_decay`,
`mass_node`, `cap_node`) receives the margin only to pass it to `stage_margin`. Here the margin is
stated in terms of `j`:

  `free_stage_margin`: `m · 2W₀ ≤ J₀` from `2 m w ≤ j` (i.e. `2m ≤ σ₀`).

## Results (free terms)

* `free_stage_margin`, `free_stage_kernel_den`, `free_stage_node_decay`: the decay at a node of the
  free stage zero from `w ≥ 1`, `v ≥ 1`, the margin `2 m w ≤ j` and the decay guard at the node;
* `free_stage_den_gk`, `free_stage_node_eq`, `freeNodeIndex`, `free_stage_node_range`,
  `free_stage_density_range`, `free_stage_weight_decay`: `DecayCapNode` for the free stage zero;
* the payment, as in `DecayCapWindow`: `freePayStage g = freeStage (freeKernelGrid g) (freeLogInputs g)`,
  its window `freePayWindow`, the decay cost sum `freeDecaySum` (a program `freeDecayRaise` of the
  datum: it reads `j` but not the kernel clock), the raised grid `freeDecayGrid g` (kernel clock
  `+ freeDecayRaise`), and `free_decay_guard_paid`: **the decay guard of
  `freePayStage (freeDecayGrid g)` on its window, with no hypothesis**.

Not proved here: `w ≥ 1`, `v ≥ 1`, the margin, the decay guard and `sourceReady` are explicit
hypotheses of the node lemmas (the guard is discharged for the raised grid by `free_decay_guard_paid`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel sourceReady)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid kernel_denominator_at)
open BlockCoverStage (node_den_stage)
open AnchoredChainGrid (anchorGrid anchor_den_at anchor_node_num split_weight_body_at)
open KernelExpWeights (stage_node_num node_num_congr)
open NormalisedJoinStep (scale_body_at scaled_body_at)
open ContinuationAssembly (firstDemand)
open OneBlockJoin (joinBound)
open DecayCapSum (dyadicIndex dyadic_index_bounds)
open DecayCapWindow (decayCost decayRoom decayGuard node_decay)
open DecayCapNode (weight_decay)
open FreeNumeratorGrid (freeGrid freeAnchor freeStage freeWindowProgram freeNormWeight free_kernel_denominator
  free_initial_numerator)
open FreeNumeratorTop (freeKernelGrid freeLogInputs freeKernelRaise)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The free stage zero -/

/-- **The margin**: `m · 2W₀ ≤ J₀` on the free stage zero from `2 m w ≤ j` (`2m ≤ σ₀ = j/w`). -/
theorem free_stage_margin (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x m : PTm n)
    (margin : Γ ⊢[PRAAx] le (two*m*scalarAt G.kernelDenominator x) (scalarAt G.kernelNumerator x)) :
    Γ ⊢[PRAAx] le (m*(two*scalarAt (freeStage G s₀ c T P).kernelDenominator (pairT zero x)))
      (scalarAt (freeStage G s₀ c T P).kernelNumerator (pairT zero x)) := by
  let w := scalarAt G.kernelDenominator x
  let v := scalarAt G.shiftDenominator x
  have eW := free_kernel_denominator (Γ := Γ) G s₀ c T P zero x
  have eJ := free_initial_numerator (Γ := Γ) G s₀ c T P x
  have h : Γ ⊢[PRAAx] le (m*(two*(w*(two*v)))) (scalarAt G.kernelNumerator x*(two*v)) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (two*v) margin)
  exact le_congr (congrMul (.eqRefl m) (congrMul (.eqRefl two) eW.eqSymm)) eJ.eqSymm h

/-- `1 ≤ W₀` on the free stage zero. -/
theorem free_stage_kernel_den (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x)) :
    Γ ⊢[PRAAx] le one (scalarAt (freeStage G s₀ c T P).kernelDenominator (pairT zero x)) :=
  le_congr (.eqRefl one) (free_kernel_denominator G s₀ c T P zero x).eqSymm
    (Common.one_le_mul _ _ hw (Common.one_le_mul _ _ Common.one_le_two hv))

/-- **The decay at a node of the free stage zero** from `w ≥ 1`, `v ≥ 1`, the margin `2 m w ≤ j`
and the decay guard at the node. -/
theorem free_stage_node_decay (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x m : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*m*scalarAt G.kernelDenominator x) (scalarAt G.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (freeStage G s₀ c T P) i (pairT zero x))
      (decayRoom (freeStage G s₀ c T P) (pairT zero x))) :
    Γ ⊢[PRAAx] bounded (kernel (freeStage G s₀ c T P) i (pairT zero x))
      ((two*pw (nodeDen (freeStage G s₀ c T P) (pairT zero x)) m)*
        (two*pw (nodeDen (freeStage G s₀ c T P) (pairT zero x)) m))
      (pw (nodeNum (freeStage G s₀ c T P) i (pairT zero x)) m*pw (nodeNum (freeStage G s₀ c T P) i (pairT zero x)) m) :=
  node_decay _ i _ m (free_stage_kernel_den G s₀ c T P x hw hv) (free_stage_margin G s₀ c T P x m margin) guard

/-! ### One normalised weight (as `DecayCapNode`) -/

/-- The kernel denominator `b' = 2^(v+r)` of the free stage zero. -/
theorem free_stage_den_gk (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] nodeDen (freeStage G s₀ c T P) (pairT zero x) ≐
      pw two (scalarAt (freeGrid G s₀ c T P).gridClock x+scalarAt (freeAnchor G s₀ c T P) x) := by
  have h := node_den_stage (Γ := Γ) (anchorGrid (freeGrid G s₀ c T P) (freeAnchor G s₀ c T P)) zero x
  rw [anchor_den_at] at h
  exact h

/-- The kernel grid and the density grid of the free stage zero have the same nodes. -/
theorem free_stage_node_eq (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] nodeNum (freeStage G s₀ c T P) i (pairT zero x) ≐
      nodeNum (stageGrid (freeGrid G s₀ c T P)) i (pairT zero x) := by
  have room := OneBlockJoinClock.clock_anchor_room (Γ := Γ) G s₀ (joinBound G c T P) x
  have e1 := anchor_node_num (Γ := Γ) (freeGrid G s₀ c T P) (freeAnchor G s₀ c T P) i x room.andE₁
  rw [stage_node_num, stage_node_num]
  exact (node_num_congr _ i (snd_pair zero x)).eqTrans
    (e1.eqTrans (node_num_congr _ i (snd_pair zero x)).eqSymm)

/-- The dyadic index of the node `i` of the free stage zero. -/
abbrev freeNodeIndex (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) : PTm n :=
  dyadicIndex (nodeNum (freeStage G s₀ c T P) i (pairT zero x)) (scalarAt (freeStage G s₀ c T P).gridClock (pairT zero x))

/-- `a_i ≤ 2^(L_i) b' ≤ 2 a_i`. -/
theorem free_stage_node_range (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (nodeNum (freeStage G s₀ c T P) i (pairT zero x))
        (pw two (freeNodeIndex G s₀ c T P i x)*nodeDen (freeStage G s₀ c T P) (pairT zero x)) ⋏
      le (pw two (freeNodeIndex G s₀ c T P i x)*nodeDen (freeStage G s₀ c T P) (pairT zero x))
        (two*nodeNum (freeStage G s₀ c T P) i (pairT zero x)) :=
  dyadic_index_bounds _ _ (le_add_right _ _)

/-- **The density range of the node**: `a_i ≤ 2^(L_i + r) b`. -/
theorem free_stage_density_range (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (nodeNum (stageGrid (freeGrid G s₀ c T P)) i (pairT zero x))
      (pw two (freeNodeIndex G s₀ c T P i x+scalarAt (freeAnchor G s₀ c T P) x)*
        nodeDen (stageGrid (freeGrid G s₀ c T P)) (pairT zero x)) := by
  let L := freeNodeIndex G s₀ c T P i x
  let v := scalarAt (freeGrid G s₀ c T P).gridClock x
  let r := scalarAt (freeAnchor G s₀ c T P) x
  have h1 := (free_stage_node_range (Γ := Γ) G s₀ c T P i x).andE₁
  have eb' := free_stage_den_gk (Γ := Γ) G s₀ c T P x
  have eb : Γ ⊢[PRAAx] nodeDen (stageGrid (freeGrid G s₀ c T P)) (pairT zero x) ≐ pw two v :=
    node_den_stage _ zero x
  have e : Γ ⊢[PRAAx] pw two L*pw two (v+r) ≐ pw two (L+r)*pw two v :=
    (congrMul (.eqRefl _) (pw_add two v r)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] pw two L*(pw two v*pw two r) ≐ (pw two L*pw two r)*pw two v).eqTrans
        (congrMul (pw_add two L r).eqSymm (.eqRefl _)))
  exact le_congr (free_stage_node_eq G s₀ c T P i x)
    ((congrMul (.eqRefl _) eb').eqTrans (e.eqTrans (congrMul (.eqRefl _) eb.eqSymm))) h1

/-- **One normalised weight of the free stage zero under the decay**: with `m = m₁ + 1`,
`|w̃_i| ≤ (2 + (L_i + r) + c₊)(2 b'^m)²/(b (a_i^m)² 2^ν)`. -/
theorem free_stage_weight_decay (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x m : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (freeGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*m*scalarAt G.kernelDenominator x) (scalarAt G.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (freeStage G s₀ c T P) i (pairT zero x))
      (decayRoom (freeStage G s₀ c T P) (pairT zero x))) :
    Γ ⊢[PRAAx] bounded (inst2 (freeNormWeight ν G s₀ c T P) i (pairT zero x))
      (((two+(freeNodeIndex G s₀ c T P i x+scalarAt (freeAnchor G s₀ c T P) x)+
          scalarAt (stageGrid (freeGrid G s₀ c T P)).centerPos (pairT zero x))*
        ((two*pw (nodeDen (freeStage G s₀ c T P) (pairT zero x)) m)*
          (two*pw (nodeDen (freeStage G s₀ c T P) (pairT zero x)) m)))*one)
      ((nodeDen (stageGrid (freeGrid G s₀ c T P)) (pairT zero x)*
          (pw (nodeNum (freeStage G s₀ c T P) i (pairT zero x)) m*pw (nodeNum (freeStage G s₀ c T P) i (pairT zero x)) m))*
        pw two (scalarAt ν (sndT (pairT zero x)))) := by
  let gd := stageGrid (freeGrid G s₀ c T P)
  let gk := freeStage G s₀ c T P
  let y := pairT zero x
  have hk := free_stage_node_decay G s₀ c T P i x m hw hv margin guard
  have ha : Γ ⊢[PRAAx] le one (nodeNum gk i y) := le_trans (unit_positive _) (le_add_right _ _)
  have hK' : Γ ⊢[PRAAx] le one (pw (nodeNum gk i y) m*pw (nodeNum gk i y) m) :=
    Common.one_le_mul _ _ (pw_one_le ha m) (pw_one_le ha m)
  have hwgt := weight_decay gd gk i y _ _ _ hs (free_stage_density_range G s₀ c T P i x) hK' hk
  show Γ ⊢[PRAAx] bounded (inst2 (NormalisedJoinStep.scaledBody ν
    (AnchoredChainGrid.splitWeightBody gd gk)) i y) _ _
  rw [scaled_body_at, split_weight_body_at, scale_body_at]
  have h2 : Γ ⊢[PRAAx] le one (pw two (scalarAt ν (sndT y))) := pw_one_le Common.one_le_two _
  exact bounded_product _ _ _ _ one _ (Common.one_le_mul _ _ (unit_positive _) hK') h2 hwgt (radius_bounded one _ h2)

/-! ### The payment -/

/-- The free stage zero read by the consumer of the stage-zero germ. -/
abbrev freePayStage (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  freeStage (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P

/-- The window of the stage zero read by the consumer. -/
abbrev freePayWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  inst3 (freeWindowProgram (freeKernelGrid g c T P) (freeLogInputs g s₀ c T P) c T P) zero
    (firstDemand (freeKernelGrid g c T P) c T P x) x

ipra_subst freePayWindow [subst_scalarAt]

/-- The decay cost of the node `var 0` of the consumer stage at the datum `var 1`. -/
def freeDecayBody (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  decayCost (freePayStage g s₀ c T P) (var 0) (pairT zero (var 1))

/-- The decay cost sum `S(x) = ∑_(i<N₀(x)) cost_i a_i^J`. -/
def freeDecaySum (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  ap2 (sumF (freeDecayBody g s₀ c T P)) (freePayWindow g s₀ c T P x) x

/-- The decay cost sum as a program of the datum. -/
def freeDecayRaise (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 := freeDecaySum g s₀ c T P (var 0)

/-- **The free grid with the kernel clock raised by the decay cost sum.** -/
def freeDecayGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  { g with kernelClock := g.kernelClock+freeDecayRaise g s₀ c T P }

theorem free_decay_body_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    inst2 (freeDecayBody g s₀ c T P) i x = decayCost (freePayStage g s₀ c T P) i (pairT zero x) := by
  simp [freeDecayBody, inst2]

theorem free_decay_raise_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    scalarAt (freeDecayRaise g s₀ c T P) x = freeDecaySum g s₀ c T P x := by
  show Syn.subst (fun _ => x) (freeDecaySum g s₀ c T P (var 0)) = _
  simp only [freeDecaySum, subst_ap2, subst_freePayWindow, Syn.subst_var]

/-- **One node**: the decay guard of the raised consumer stage at a node `i < N₀`. -/
theorem free_decay_node_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (freePayWindow g s₀ c T P x)) :
    Γ ⊢[PRAAx] le (decayCost (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P) i (pairT zero x))
      (decayRoom (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P) (pairT zero x)) := by
  let S := freeDecaySum g s₀ c T P x
  let q := scalarAt g.kernelClock x
  let kr := scalarAt (freeKernelRaise (freeDecayGrid g s₀ c T P) c T P) x
  have h1 : Γ ⊢[PRAAx] le (decayCost (freePayStage g s₀ c T P) i (pairT zero x)) S := by
    have h := term_le_sum (freeDecayBody g s₀ c T P) (x := x) hi
    rw [free_decay_body_at] at h
    exact h
  have h2 : Γ ⊢[PRAAx] le S (unit (q+S+kr)) :=
    le_trans (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _))
      (GaussianExponentialReference.unit_monotone (by ipra_le 𝔞 q+𝔞 kr))
  have eq : scalarAt ((g.kernelClock+freeDecayRaise g s₀ c T P)+freeKernelRaise (freeDecayGrid g s₀ c T P) c T P) x =
      scalarAt g.kernelClock x+freeDecaySum g s₀ c T P x+scalarAt (freeKernelRaise (freeDecayGrid g s₀ c T P) c T P) x := by
    rw [← free_decay_raise_at]
    simp only [scalarAt, PTm.subst_add]
  have e : Γ ⊢[PRAAx] scalarAt (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P).kernelClock (pairT zero x) ≐
      scalarAt ((g.kernelClock+freeDecayRaise g s₀ c T P)+freeKernelRaise (freeDecayGrid g s₀ c T P) c T P) x :=
    ActualScheduleFamily.at_stage _ zero x
  rw [eq] at e
  have h3 : Γ ⊢[PRAAx] le (decayCost (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P) i (pairT zero x)) S := h1
  have hbJ : Γ ⊢[PRAAx] le one (pw (nodeDen (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P) (pairT zero x))
      (scalarAt (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P).kernelNumerator (pairT zero x))) :=
    pw_one_le (unit_positive _) _
  have h4 : Γ ⊢[PRAAx] le S (unit (scalarAt (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P).kernelClock (pairT zero x))) :=
    le_trans h2 (GaussianExponentialReference.unit_monotone (le_congr (.eqRefl _) e.eqSymm (le_refl _)))
  unfold decayRoom
  exact le_trans h3 (le_trans h4 (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hbJ)))

/-- **The decay guard is paid** on the window of the raised consumer stage. -/
theorem free_decay_guard_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] decayGuard (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P)
      (freePayWindow (freeDecayGrid g s₀ c T P) s₀ c T P x) (pairT zero x) := by
  show Γ ⊢[PRAAx] decayGuard (freePayStage (freeDecayGrid g s₀ c T P) s₀ c T P) (freePayWindow g s₀ c T P x)
    (pairT zero x)
  unfold decayGuard
  refine .allI (.impI ?_)
  have hi : (lt (var 0) (Syn.shift (freePayWindow g s₀ c T P x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (freePayWindow g s₀ c T P (Syn.shift x)) := by
    have e : (Syn.shift (freePayWindow g s₀ c T P x) : PTm (n+1)) = freePayWindow g s₀ c T P (Syn.shift x) := by
      simp only [Syn.shift, subst_freePayWindow]
    rw [← e]
    exact Prf.hyp0
  have h := free_decay_node_paid g s₀ c T P (var 0) (Syn.shift x) hi
  have e2 : (Syn.shift (pairT zero x) : PTm (n+1)) = pairT zero (Syn.shift x) := by simp [Syn.shift]
  rw [e2]
  exact h

#print axioms free_stage_margin
#print axioms free_stage_node_decay
#print axioms free_stage_node_eq
#print axioms free_stage_density_range
#print axioms free_stage_weight_decay
#print axioms free_decay_node_paid
#print axioms free_decay_guard_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorDecay
