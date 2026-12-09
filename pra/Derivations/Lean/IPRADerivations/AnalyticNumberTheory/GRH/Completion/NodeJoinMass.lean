import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorDisk

/-!
# The stage-zero weights of the node-source continuation: decay, normalisation, payment

Notation of `NodeJoinGrid`: the grid of the continuation `G = nodeGrid g s₀ c T P` (dyadic clock `v`,
`b = 2^v`), the fixed anchor exponent `r`, the kernel grid `gk = anchoredStage G r` with denominator
`b' = 2^(v+r)` at the stage zero, the node-source density `ρ = nodeDensityBody G s₀` (independent
of the demand), the weights `nodeJoinWeight ν g s₀ c T P = scaledBody ν (rhoWeight ρ G r)` and the
arguments `nodeJoinArgument g s₀ c T P` of `gk`, and the uniform centre cap `C(x)`
(`NodeJoinCap.centreCap`).

## One node

The node `a_i = b' + o' + i` of `gk` at the stage zero has the dyadic index `L_i`
(`a_i ≤ 2^(L_i) b' ≤ 2a_i`), so `a_i ≤ 2^(L_i + r) b` and the uniform density cap
(`NodeJoinCap.uniform_node_density_cap`) gives `|ρ_i| ≤ a_i (2 + L_i + r + C)/b`. With the decay of
the kernel (`DecayCapWindow.node_decay`, the margin `2 m w ≤ j_k`) one normalised weight satisfies

  `|w̃_i| ≤ (2 + (L_i + r) + C) (2 b'^m)² / (b (a_i^m)² 2^ν)`           (`node_stage_weight_decay`).

This is `FreeNumeratorDecay.free_stage_weight_decay` with the stored centre `c₊` of the one-block
grid replaced by the uniform cap `C(x)`; the density is read through the cap only.

## The normalisation

`Y = 2 + r + C(x)` (`nodeBaseConst`), `nodeNorm g s₀ = r + binaryLength(32 Y 2^(64u))`: a program of
the near order and the shift numerator of `g` and of `s₀`, **independent of the demand**. The
radius-32 cap built from it is `NodeJoinDisk`.

## The decay guard

`node_decay_node_paid`, `node_decay_guard_paid`: the decay guard of the stage zero of the grid of the
continuation on its window, with no hypothesis (the kernel clock of `nodeGrid` contains the decay cost
sum `nodeDecayRaise`; as `FreeNumeratorDecay.free_decay_guard_paid`).

Not proved here (explicit hypotheses of `node_stage_weight_decay`): `srcF`, the clock floor
`v(x) ≤ logMin(s₀)(x)`, `w ≥ 1`, `v' ≥ 1`, the margin `2 m w ≤ j_k` and the decay guard at the node.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel argumentBody argument_body_at)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid at_stage kernel_numerator_at kernel_denominator_at)
open BlockCoverStage (node_den_stage)
open BlockNodesLift (subst_source)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData buffer_as_nodes node_at)
open DensityUpperCap (bounded_rescale)
open DecayCapSum (square_sum squareTerms dyadicIndex dyadic_index_bounds)
open DecayCapWindow (decayCost decayRoom decayGuard node_decay)
open DecayCapNode (node_core)
open DecayCapMass (norm_arith)
open DecayCapDisk (argument_cap exp_cap cap_envelope_arith subst_decayGuard)
open KernelExpWeights (stage_node_num node_num_congr node_den_congr)
open AnchoredChainGrid (anchorGrid anchor_den_at anchor_node_num anchoredStage)
open NormalisedJoinStep (scaledBody scale_body_at scaled_body_at)
open NodeJoinCap (centreCap subst_centreCap nodeDensityBody node_density_body_at uniform_node_density_cap)
open NodeJoinWeight (rhoWeight rho_weight_at)
open NodeJoinGrid (nodeExp nodeGrid node_anchor_room nodePayStage nodePayWindow subst_nodePayWindow nodeDecayBody
  nodeDecaySum nodeDecayRaise)
open FreeNumeratorTop (freeKernelRaise)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The data -/

/-- The kernel grid of the continuation. -/
abbrev nodeJoinStage (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)

/-- **The normalised node-source weights** of the continuation. -/
abbrev nodeJoinWeight (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  scaledBody ν (rhoWeight (nodeDensityBody (nodeGrid g s₀ c T P) s₀) (nodeGrid g s₀ c T P) (nodeExp g s₀))

/-- The arguments of the continuation. -/
abbrev nodeJoinArgument (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  argumentBody (nodeJoinStage g s₀ c T P)

/-- The kernel denominator `b' = 2^(v+r)` of the stage zero. -/
def nodeKDen (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  nodeDen (nodeJoinStage g s₀ c T P) (pairT zero x)
ipra_subst nodeKDen [nodeDen, subst_scalarAt]

/-- The normalised denominator `B = b 2^ν`. -/
def nodeNormDen (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  nodeDen (stageGrid (nodeGrid g s₀ c T P)) (pairT zero x)*pw two (scalarAt ν (sndT (pairT zero x)))
ipra_subst nodeNormDen [nodeDen, subst_scalarAt]

/-- The base constant `Y = 2 + r + C(x)`. -/
def nodeBaseConst (g : Grid) (s₀ : Inputs) (x : PTm n) : PTm n :=
  two+scalarAt (nodeExp g s₀) x+centreCap s₀ x
ipra_subst nodeBaseConst [subst_scalarAt, subst_centreCap]

/-- The constant `32 Y 2^(64u)` of the normalisation. -/
def nodeLogConst (g : Grid) (s₀ : Inputs) (x : PTm n) : PTm n :=
  num 32*nodeBaseConst g s₀ x*pw two (num 64*scalarAt g.shiftNumerator x)
ipra_subst nodeLogConst [subst_nodeBaseConst, subst_scalarAt]

/-- The exponent `r + binaryLength(32 Y 2^(64u))`. -/
def nodeLogExponent (g : Grid) (s₀ : Inputs) (x : PTm n) : PTm n :=
  scalarAt (nodeExp g s₀) x+binaryLength (nodeLogConst g s₀ x)
ipra_subst nodeLogExponent [subst_scalarAt, subst_binaryLength, subst_nodeLogConst]

/-- **The logarithmic normalisation** `ν = r + binaryLength(32 (2 + r + C) 2^(64u))`: a program of the
near order and the shift of `g` and of `s₀`; it does not read the demand. -/
def nodeNorm (g : Grid) (s₀ : Inputs) : PTm 1 := nodeLogExponent g s₀ (var 0)

/-- The cap envelope `X = 4 Y 2^(2(32u+1))`. -/
def nodeCapEnvelope (g : Grid) (s₀ : Inputs) (x : PTm n) : PTm n :=
  num 4*nodeBaseConst g s₀ x*pw two (two*(num 32*scalarAt g.shiftNumerator x+one))
ipra_subst nodeCapEnvelope [subst_nodeBaseConst, subst_scalarAt]

theorem node_norm_at (g : Grid) (s₀ : Inputs) (x : PTm n) :
    scalarAt (nodeNorm g s₀) x = nodeLogExponent g s₀ x := by
  show Syn.subst (fun _ => x) (nodeLogExponent g s₀ (var 0)) = _
  simp only [subst_nodeLogExponent, Syn.subst_var]

/-- `2^ν = 2^(r + Λ)` at the stage datum. -/
theorem node_norm_pow (g : Grid) (s₀ : Inputs) (x : PTm n) :
    Γ ⊢[PRAAx] pw two (scalarAt (nodeNorm g s₀) (sndT (pairT zero x))) ≐
      pw two (scalarAt (nodeExp g s₀) x+binaryLength (nodeLogConst g s₀ x)) := by
  have e : Γ ⊢[PRAAx] scalarAt (nodeNorm g s₀) (sndT (pairT zero x)) ≐ scalarAt (nodeNorm g s₀) x :=
    Prf.eqCongr (nodeNorm g s₀) fun _ => snd_pair _ _
  rw [node_norm_at g s₀ x] at e
  exact congrAp2 powF e (.eqRefl two)

/-! ### The stage zero -/

theorem stage_node_den (g₀ : Grid) (y : PTm n) : nodeDen (stageGrid g₀) y = nodeDen g₀ (sndT y) := by
  simp only [nodeDen, stageGrid, ActualScheduleFamily.at_datum]

/-- The kernel denominator `b' = 2^(v+r)`. -/
theorem node_stage_den_gk (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] nodeDen (nodeJoinStage g s₀ c T P) (pairT zero x) ≐
      pw two (scalarAt g.gridClock x+scalarAt (nodeExp g s₀) x) := by
  have h := node_den_stage (Γ := Γ) (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) zero x
  rw [anchor_den_at] at h
  exact h

/-- The nodes of the kernel grid at the stage zero are those of the base grid. -/
theorem node_stage_node_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] nodeNum (nodeJoinStage g s₀ c T P) i (pairT zero x) ≐ nodeNum (nodeGrid g s₀ c T P) i x := by
  have room := node_anchor_room (Γ := Γ) g s₀ c T P x
  have e1 := anchor_node_num (Γ := Γ) (nodeGrid g s₀ c T P) (nodeExp g s₀) i x room.andE₁
  rw [stage_node_num]
  exact (node_num_congr _ i (snd_pair zero x)).eqTrans e1

/-- The dyadic index of the node `i` of the stage zero. -/
abbrev nodeIndex (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) : PTm n :=
  dyadicIndex (nodeNum (nodeJoinStage g s₀ c T P) i (pairT zero x))
    (scalarAt (nodeJoinStage g s₀ c T P).gridClock (pairT zero x))

/-- `a_i ≤ 2^(L_i) b' ≤ 2 a_i`. -/
theorem node_stage_range (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (nodeNum (nodeJoinStage g s₀ c T P) i (pairT zero x))
        (pw two (nodeIndex g s₀ c T P i x)*nodeDen (nodeJoinStage g s₀ c T P) (pairT zero x)) ⋏
      le (pw two (nodeIndex g s₀ c T P i x)*nodeDen (nodeJoinStage g s₀ c T P) (pairT zero x))
        (two*nodeNum (nodeJoinStage g s₀ c T P) i (pairT zero x)) :=
  dyadic_index_bounds _ _ (le_add_right _ _)

/-- **The density range of the node** at the base datum: `a_i ≤ 2^(L_i + r) b`. -/
theorem node_density_range (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (nodeNum (nodeGrid g s₀ c T P) i x)
      (pw two (nodeIndex g s₀ c T P i x+scalarAt (nodeExp g s₀) x)*nodeDen (nodeGrid g s₀ c T P) x) := by
  have h1 := (node_stage_range (Γ := Γ) g s₀ c T P i x).andE₁
  have eb' := node_stage_den_gk (Γ := Γ) g s₀ c T P x
  have e : Γ ⊢[PRAAx] pw two (nodeIndex g s₀ c T P i x)*pw two (scalarAt g.gridClock x+scalarAt (nodeExp g s₀) x) ≐
      pw two (nodeIndex g s₀ c T P i x+scalarAt (nodeExp g s₀) x)*pw two (scalarAt g.gridClock x) :=
    (congrMul (.eqRefl _) (pw_add two _ _)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] pw two (nodeIndex g s₀ c T P i x)*(pw two (scalarAt g.gridClock x)*
          pw two (scalarAt (nodeExp g s₀) x)) ≐
        (pw two (nodeIndex g s₀ c T P i x)*pw two (scalarAt (nodeExp g s₀) x))*pw two (scalarAt g.gridClock x)).eqTrans
        (congrMul (pw_add two _ _).eqSymm (.eqRefl _)))
  exact le_congr (node_stage_node_eq g s₀ c T P i x) ((congrMul (.eqRefl _) eb').eqTrans e) h1

/-- **The uniform density cap at a node of the stage zero**, read at the stage datum. -/
theorem node_rho_cap (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x)) :
    Γ ⊢[PRAAx] bounded (inst2 (nodeDensityBody (nodeGrid g s₀ c T P) s₀) i (sndT (pairT zero x)))
      (nodeNum (stageGrid (nodeGrid g s₀ c T P)) i (pairT zero x)*
        (two+(nodeIndex g s₀ c T P i x+scalarAt (nodeExp g s₀) x)+centreCap s₀ x))
      (nodeDen (stageGrid (nodeGrid g s₀ c T P)) (pairT zero x)) := by
  have h := uniform_node_density_cap (nodeGrid g s₀ c T P) s₀ i x _ srcF clock (node_density_range g s₀ c T P i x)
  rw [← node_density_body_at] at h
  have e := snd_pair (Γ := Γ) zero x
  rw [stage_node_num, stage_node_den]
  exact bound_congr (congrInst2 _ (.eqRefl i) e).eqSymm (congrMul (node_num_congr _ i e).eqSymm (.eqRefl _))
    (node_den_congr _ e).eqSymm h

/-- One weight with a density cap and a rational kernel bound. -/
theorem rho_weight_decay (ρ : PTm 2) (G : Grid) (r : PTm 1) (i y C K K' : PTm n)
    (hρ : Γ ⊢[PRAAx] bounded (inst2 ρ i (sndT y)) (nodeNum (stageGrid G) i y*C) (nodeDen (stageGrid G) y))
    (hK' : Γ ⊢[PRAAx] le one K') (hk : Γ ⊢[PRAAx] bounded (kernel (anchoredStage G r) i y) K K') :
    Γ ⊢[PRAAx] bounded (inst2 (rhoWeight ρ G r) i y) (C*K) (nodeDen (stageGrid G) y*K') := by
  rw [rho_weight_at]
  let a := nodeNum (stageGrid G) i y
  let b := nodeDen (stageGrid G) y
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha1 : Γ ⊢[PRAAx] le one a := le_trans hb (le_add_right _ _)
  have hJ : Γ ⊢[PRAAx] bounded (radiusPoint one a) one a := radius_bounded one a ha1
  have hJκ := bounded_product _ _ one a K K' ha1 hK' hJ hk
  have haK : Γ ⊢[PRAAx] le one (a*K') := Common.one_le_mul _ _ ha1 hK'
  have hw := bounded_product _ _ (a*C) b (one*K) (a*K') hb haK hρ hJκ
  have e : Γ ⊢[PRAAx] (a*C*(one*K))*(b*K') ≐ (C*K)*(b*(a*K')) := by ipra_ring
  exact bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ hb haK) (Common.one_le_mul _ _ hb hK') hw
    (le_congr (.eqRefl _) e (le_refl _))

/-- **The margin** `m · 2W₀ ≤ J₀` at the stage zero from `2 m w ≤ j_k`. -/
theorem node_stage_margin (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x m : PTm n)
    (margin : Γ ⊢[PRAAx] le (two*m*scalarAt g.kernelDenominator x) (scalarAt g.kernelNumerator x)) :
    Γ ⊢[PRAAx] le (m*(two*scalarAt (nodeJoinStage g s₀ c T P).kernelDenominator (pairT zero x)))
      (scalarAt (nodeJoinStage g s₀ c T P).kernelNumerator (pairT zero x)) := by
  have eW := kernel_denominator_at (Γ := Γ) (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) zero x
  have eJ := (kernel_numerator_at (Γ := Γ) (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) zero x).eqTrans
    ((congrMonus (.eqRefl _) (zero_mul _)).eqTrans (monus_zero _))
  have h : Γ ⊢[PRAAx] le (m*(two*(scalarAt g.kernelDenominator x*(two*scalarAt g.shiftDenominator x))))
      (scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x)) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (two*scalarAt g.shiftDenominator x) margin)
  exact le_congr (congrMul (.eqRefl m) (congrMul (.eqRefl two) eW.eqSymm)) eJ.eqSymm h

/-- **One normalised weight of the stage zero under the decay** (`m = m₁ + 1`). -/
theorem node_stage_weight_decay (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x m : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*m*scalarAt g.kernelDenominator x) (scalarAt g.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (nodeJoinStage g s₀ c T P) i (pairT zero x))
      (decayRoom (nodeJoinStage g s₀ c T P) (pairT zero x))) :
    Γ ⊢[PRAAx] bounded (inst2 (nodeJoinWeight ν g s₀ c T P) i (pairT zero x))
      (((two+(nodeIndex g s₀ c T P i x+scalarAt (nodeExp g s₀) x)+centreCap s₀ x)*
        ((two*pw (nodeDen (nodeJoinStage g s₀ c T P) (pairT zero x)) m)*
          (two*pw (nodeDen (nodeJoinStage g s₀ c T P) (pairT zero x)) m)))*one)
      ((nodeDen (stageGrid (nodeGrid g s₀ c T P)) (pairT zero x)*
          (pw (nodeNum (nodeJoinStage g s₀ c T P) i (pairT zero x)) m*
            pw (nodeNum (nodeJoinStage g s₀ c T P) i (pairT zero x)) m))*
        pw two (scalarAt ν (sndT (pairT zero x)))) := by
  let gk := nodeJoinStage g s₀ c T P
  let y := pairT zero x
  have hW : Γ ⊢[PRAAx] le one (scalarAt gk.kernelDenominator y) :=
    le_congr (.eqRefl one) (kernel_denominator_at (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) zero x).eqSymm
      (Common.one_le_mul _ _ hw (Common.one_le_mul _ _ Common.one_le_two hv))
  have hk := node_decay gk i y m hW (node_stage_margin g s₀ c T P x m margin) guard
  have ha : Γ ⊢[PRAAx] le one (nodeNum gk i y) := le_trans (unit_positive _) (le_add_right _ _)
  have hK' : Γ ⊢[PRAAx] le one (pw (nodeNum gk i y) m*pw (nodeNum gk i y) m) :=
    Common.one_le_mul _ _ (pw_one_le ha m) (pw_one_le ha m)
  have hwgt := rho_weight_decay _ (nodeGrid g s₀ c T P) (nodeExp g s₀) i y _ _ _
    (node_rho_cap g s₀ c T P i x srcF clock) hK' hk
  show Γ ⊢[PRAAx] bounded (inst2 (scaledBody ν
    (rhoWeight (nodeDensityBody (nodeGrid g s₀ c T P) s₀) (nodeGrid g s₀ c T P) (nodeExp g s₀))) i y) _ _
  rw [scaled_body_at, scale_body_at]
  have h2 : Γ ⊢[PRAAx] le one (pw two (scalarAt ν (sndT y))) := pw_one_le Common.one_le_two _
  exact bounded_product _ _ _ _ one _ (Common.one_le_mul _ _ (unit_positive _) hK') h2 hwgt (radius_bounded one _ h2)

/-! ### The decay guard of the stage zero -/

theorem node_decay_body_at (g : Grid) (s₀ : Inputs) (i x : PTm n) :
    inst2 (nodeDecayBody g s₀) i x = decayCost (nodePayStage g s₀) i (pairT zero x) := by
  simp [nodeDecayBody, inst2]

theorem node_decay_raise_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    scalarAt (nodeDecayRaise g s₀ c T P) x = nodeDecaySum g s₀ c T P x := by
  show Syn.subst (fun _ => x) (nodeDecaySum g s₀ c T P (var 0)) = _
  simp only [nodeDecaySum, subst_ap2, subst_nodePayWindow, Syn.subst_var]

/-- **One node**: the decay guard of the stage zero of the grid of the continuation at a node of the
window. -/
theorem node_decay_node_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (nodePayWindow g s₀ c T P x)) :
    Γ ⊢[PRAAx] le (decayCost (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)) i (pairT zero x))
      (decayRoom (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)) (pairT zero x)) := by
  let S := nodeDecaySum g s₀ c T P x
  let q := scalarAt g.kernelClock x
  let kr := scalarAt (freeKernelRaise g c T P) x
  have h1 : Γ ⊢[PRAAx] le (decayCost (nodePayStage g s₀) i (pairT zero x)) S := by
    have h := term_le_sum (nodeDecayBody g s₀) (x := x) hi
    rw [node_decay_body_at] at h
    exact h
  have h2 : Γ ⊢[PRAAx] le S (unit (q+kr+S)) :=
    le_trans (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _))
      (GaussianExponentialReference.unit_monotone (by ipra_le 𝔞 q+𝔞 kr))
  have eq : scalarAt (g.kernelClock+freeKernelRaise g c T P+nodeDecayRaise g s₀ c T P) x =
      scalarAt g.kernelClock x+scalarAt (freeKernelRaise g c T P) x+nodeDecaySum g s₀ c T P x := by
    rw [← node_decay_raise_at]
    simp only [scalarAt, PTm.subst_add]
  have e : Γ ⊢[PRAAx] scalarAt (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)).kernelClock (pairT zero x) ≐
      scalarAt (g.kernelClock+freeKernelRaise g c T P+nodeDecayRaise g s₀ c T P) x :=
    ActualScheduleFamily.at_stage _ zero x
  rw [eq] at e
  have h3 : Γ ⊢[PRAAx] le (decayCost (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)) i (pairT zero x)) S := h1
  have hbJ : Γ ⊢[PRAAx] le one (pw (nodeDen (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)) (pairT zero x))
      (scalarAt (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)).kernelNumerator (pairT zero x))) :=
    pw_one_le (unit_positive _) _
  have h4 : Γ ⊢[PRAAx] le S (unit (scalarAt (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)).kernelClock
      (pairT zero x))) :=
    le_trans h2 (GaussianExponentialReference.unit_monotone (le_congr (.eqRefl _) e.eqSymm (le_refl _)))
  unfold decayRoom
  exact le_trans h3 (le_trans h4 (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hbJ)))

/-- **The decay guard is paid** on the stage-zero window of the grid of the continuation. -/
theorem node_decay_guard_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] decayGuard (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)) (nodePayWindow g s₀ c T P x)
      (pairT zero x) := by
  unfold decayGuard
  refine .allI (.impI ?_)
  have hi : (lt (var 0) (Syn.shift (nodePayWindow g s₀ c T P x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (nodePayWindow g s₀ c T P (Syn.shift x)) := by
    have e : (Syn.shift (nodePayWindow g s₀ c T P x) : PTm (n+1)) = nodePayWindow g s₀ c T P (Syn.shift x) := by
      simp only [Syn.shift, subst_nodePayWindow]
    rw [← e]
    exact Prf.hyp0
  have h := node_decay_node_paid g s₀ c T P (var 0) (Syn.shift x) hi
  have e2 : (Syn.shift (pairT zero x) : PTm (n+1)) = pairT zero (Syn.shift x) := by simp [Syn.shift]
  rw [e2]
  exact h


#print axioms node_stage_node_eq
#print axioms node_density_range
#print axioms node_rho_cap
#print axioms node_stage_weight_decay
#print axioms node_decay_guard_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinMass
