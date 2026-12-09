import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapDisk

/-!
# The radius-32 cap of the free-numerator stage-zero self germ

`DecayCapDisk` for the free grid of `FreeNumeratorGrid`. Notation of `FreeNumeratorNorm`: the
normalised weights `w̃_i = freeNormWeight ν G s₀ c T P`, the arguments `α_i = freeArgument G s₀ c T P`,
`b' = freeKDen`, `B = freeNormDen`, `Y = freeBaseConst`, and the self germ
`F(z) = buffer w̃ α d N (0,x) (z) = ∑_(i<N) w̃_i E_(d+1)(z α_i)`.

The proof is that of `DecayCapDisk` verbatim (the argument bound `argument_cap`, the exponential
majorant `exp_cap`, `DecayCapNode.node_core` with `e = 64u`, `m₁ = 32u + 1`, the square sum of
`DecayCapSum`, and `ν = freeLogNorm`), except that the decay exponent `m = 32u + 2` is admitted by
the **free margin**

  `2 (32u + 2) w ≤ j`,   i.e. `σ₀ = j/w ≥ 64u + 4`

(`FreeNumeratorDecay.free_stage_margin`) instead of `2(32u + 2) ≤ T u`.

* `free_cap_node`: `|w̃_i E_(d+1)(z α_i)| ≤ X b'²/((b'+i)² B)` on `|z| ≤ 32`, `X = 4 Y 2^(64u+2)`;
* `free_window_cap`: `|F(z)| ≤ 2 X b'/B` for every degree, every window under the decay guard;
* `free_disk_point`, `free_block_cap_window`: **`cap₀`**, `diskCap F 32 1 K 1` for
  `ν = freeLogNorm`, every degree, every window under the decay guard, every `K ≥ 1`.

Not proved here (explicit hypotheses): `sourceReady` of the density grid
(`FreeNumeratorNorm.free_stage_ready`), `w ≥ 1`, `v ≥ 1`, the free margin, the decay guard on the
window (paid by `FreeNumeratorDecay.free_decay_guard_paid`) and `1 ≤ K`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorDisk

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen argument_body_at sourceReady subst_sourceReady)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid)
open BlockCoverStage (node_den_stage)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData buffer_as_nodes node_at)
open DensityUpperCap (bounded_rescale)
open DecayCapSum (square_sum squareTerms)
open DecayCapWindow (decayCost decayRoom decayGuard)
open DecayCapNode (node_core)
open DecayCapMass (norm_arith)
open DecayCapDisk (argument_cap exp_cap cap_envelope_arith subst_decayGuard)
open FreeNumeratorGrid (freeGrid freeAnchor freeStage freeArgument freeNormWeight)
open FreeNumeratorDecay (freeNodeIndex free_stage_weight_decay free_stage_den_gk free_stage_node_range)
open FreeNumeratorNorm (freeKDen subst_freeKDen freeNormDen subst_freeNormDen freeBaseConst subst_freeBaseConst
  freeLogConst freeLogNorm free_log_norm_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The cap envelope `X = 4 Y 2^(2(32u+1))`. -/
def freeCapEnvelope (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  num 4*freeBaseConst G s₀ c T P x*pw two (two*(num 32*scalarAt G.shiftNumerator x+one))
ipra_subst freeCapEnvelope [subst_freeBaseConst, subst_scalarAt]

/-- `2 X = 32 Y 2^(64u) ≤ 2^(binaryLength …)`. -/
theorem free_cap_constant_le (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (two*freeCapEnvelope G s₀ c T P x) (pw two (binaryLength (freeLogConst G s₀ c T P x))) := by
  let u := scalarAt G.shiftNumerator x
  have eP : Γ ⊢[PRAAx] pw two (two*(num 32*u+one)) ≐ pw two (num 64*u)*(two*two) :=
    (congrAp2 powF (by dsimp only [u]; ipra_ring : Γ ⊢[PRAAx] two*(num 32*u+one) ≐ num 64*u+two) (.eqRefl two)).eqTrans
      ((pw_add two (num 64*u) two).eqTrans (congrMul (.eqRefl _) ((pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl two)))))
  exact le_congr ((congrMul (.eqRefl two) (congrMul (.eqRefl _) eP)).eqTrans (by dsimp only [u, freeLogConst]; ipra_ring)).eqSymm
    (.eqRefl _) (binary_length_correct (freeLogConst G s₀ c T P x)).andE₁

/-- **The inverse-square envelope of one node term** `w̃_i E_(d+1)(z α_i)` on `|z| ≤ 32`
(decay exponent `m = 32u + 2`, free margin `2(32u + 2) w ≤ j`). -/
theorem free_cap_node (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x z d : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (freeGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator x+two)*scalarAt G.kernelDenominator x)
      (scalarAt G.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (freeStage G s₀ c T P) i (pairT zero x))
      (decayRoom (freeStage G s₀ c T P) (pairT zero x)))
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (inst2 (nodeBody (freeNormWeight ν G s₀ c T P) (freeArgument G s₀ c T P)) i
        (nodeData (succ d) z (pairT zero x)))
      (freeCapEnvelope G s₀ c T P x*(freeKDen G s₀ c T P x*freeKDen G s₀ c T P x))
      ((freeKDen G s₀ c T P x+i)*(freeKDen G s₀ c T P x+i)*freeNormDen ν G s₀ c T P x) := by
  let gk := freeStage G s₀ c T P
  let y := pairT zero x
  let u := scalarAt G.shiftNumerator x
  let m₁ := num 32*u+one
  let b' := nodeDen gk y
  let a := nodeNum gk i y
  let L := freeNodeIndex G s₀ c T P i x
  let r := scalarAt (freeAnchor G s₀ c T P) x
  let cp := scalarAt (stageGrid (freeGrid G s₀ c T P)).centerPos y
  let bd := nodeDen (stageGrid (freeGrid G s₀ c T P)) y
  let N2 := pw two (scalarAt ν (sndT y))
  -- the weight
  have hk := free_stage_weight_decay ν G s₀ c T P i x (succ m₁) hs hw hv
    (le_congr (by dsimp only [u, m₁]; ipra_ring) (.eqRefl _) margin) guard
  ipra_rw [pw_succ b' m₁, pw_succ a m₁] at hk using [subst_bounded]
  -- the argument and the exponential
  have hα : Γ ⊢[PRAAx] bounded (inst2 (freeArgument G s₀ c T P) i y) (u*L) one := by
    show Γ ⊢[PRAAx] bounded (inst2 (PrimeRemainderDyadicLaplaceQuadrature.argumentBody gk) i y) (u*L) one
    rw [argument_body_at]
    exact bound_congr (.eqRefl _) (congrMul (ActualScheduleFamily.at_stage _ zero x) (.eqRefl L)) (.eqRefl _)
      (argument_cap gk i y L hs.andE₂.andE₂.andE₁ (free_stage_node_range G s₀ c T P i x).andE₁)
  have hE := GaussianPositiveExponentialMajorant.disk_bound _ (num 32*(u*L)) d
    (bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
      (bounded_product _ _ (num 32) one (u*L) one (le_refl one) (le_refl one) hz hα))
  -- the product
  have ha : Γ ⊢[PRAAx] le one a := le_trans (unit_positive _) (le_add_right _ _)
  have hb : Γ ⊢[PRAAx] le one bd := unit_positive _
  have hB : Γ ⊢[PRAAx] le one ((bd*((pw a m₁*a)*(pw a m₁*a)))*N2) := by ipra_pos [ha, hb]
  have hterm := bound_congr (node_at (freeNormWeight ν G s₀ c T P) (freeArgument G s₀ c T P) i (succ d) z y).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_product _ _ _ _ _ one hB (le_refl one) hk hE)
  -- the arithmetic
  have core := node_core (Γ := Γ) (two+r+cp) L (pw (num 3) (num 32*(u*L))) (num 64*u) m₁ b' a (b'+i) (by ipra_pos)
    (exp_cap u L) (by dsimp only [m₁]; ipra_le 1) (free_stage_node_range G s₀ c T P i x).andE₂ (add_le_add_left b' (le_add_left i _))
  have hs1 : Γ ⊢[PRAAx] le one (b'+i) := le_trans (unit_positive _) (le_add_right _ _)
  have hB' : Γ ⊢[PRAAx] le one ((b'+i)*(b'+i)*(bd*N2)) := by ipra_pos [hs1, hb]
  exact bounded_rescale _ _ _ _ _ (by ipra_pos [hB]) hB' hterm
    (cap_envelope_arith L r cp (pw (num 3) (num 32*(u*L))) (pw b' m₁) b' (b'+i) (pw a m₁) a (pw two (two*m₁)) bd N2 core)

/-- **The window**: `|F(z)| ≤ 2 X b'/B` for every degree, every window under the decay guard and
every `|z| ≤ 32`. -/
theorem free_window_cap (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x z d : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (freeGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator x+two)*scalarAt G.kernelDenominator x)
      (scalarAt G.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (freeStage G s₀ c T P) N (pairT zero x))
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer (freeNormWeight ν G s₀ c T P) (freeArgument G s₀ c T P) d N (pairT zero x)) z)
      (two*freeCapEnvelope G s₀ c T P x*freeKDen G s₀ c T P x) (freeNormDen ν G s₀ c T P x) := by
  refine bound_congr (buffer_as_nodes _ _ d N (pairT zero x) z).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine square_sum _ N _ _ _ _ (unit_positive _) (Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)) ?_
  unfold squareTerms
  ipra_enter [hi] with [hs, hw, hv, margin, hz] using
    [subst_sourceReady, subst_scalarAt, subst_bounded, subst_nodeData, subst_freeKDen, subst_freeNormDen, subst_freeCapEnvelope, LeanProofs.IPRA.PTm.subst_num]
  exact free_cap_node ν G s₀ c T P (var 0) (Syn.shift x) (Syn.shift z) (Syn.shift d) hs hw hv margin
    (by simpa only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_zero] using guard.allOpen.wk.impE hi) hz

/-- **One point of the disk**: `|F(z)| ≤ K` for `ν = freeLogNorm`, `|z| ≤ 32` and `1 ≤ K`. -/
theorem free_disk_point (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x z d K : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (freeGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator x+two)*scalarAt G.kernelDenominator x)
      (scalarAt G.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (freeStage G s₀ c T P) N (pairT zero x))
    (hc1 : Γ ⊢[PRAAx] le one K)
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer (freeNormWeight (freeLogNorm G s₀ c T P) G s₀ c T P) (freeArgument G s₀ c T P)
      d N (pairT zero x)) z) K one :=
  bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _))
    (le_refl one) (free_window_cap _ G s₀ c T P N x z d hs hw hv margin guard hz)
    (le_trans (norm_arith _ _ _ _ _ (scalarAt (freeAnchor G s₀ c T P) x) _ (free_stage_den_gk G s₀ c T P x)
      (node_den_stage _ zero x) (free_log_norm_pow G s₀ c T P x) (free_cap_constant_le G s₀ c T P x))
      (mul_le_mul_right _ hc1))

/-- **`cap₀` on every window**: `diskCap F 32 1 K 1` for `ν = freeLogNorm`, every degree `d` and every
window `N` under the decay guard, on the free grid under the free margin. -/
theorem free_block_cap_window (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x d K : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (freeGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator x+two)*scalarAt G.kernelDenominator x)
      (scalarAt G.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (freeStage G s₀ c T P) N (pairT zero x))
    (hc1 : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] diskCap (buffer (freeNormWeight (freeLogNorm G s₀ c T P) G s₀ c T P) (freeArgument G s₀ c T P)
      d N (pairT zero x)) (num 32) one K one := by
  unfold diskCap
  ipra_enter [hz] with [hs, hw, hv, margin, guard, hc1] using
    [subst_sourceReady, subst_scalarAt, subst_decayGuard, subst_buffer, LeanProofs.IPRA.PTm.subst_num]
  exact free_disk_point G s₀ c T P _ _ (var 0) _ _ hs hw hv margin guard hc1 hz

#print axioms free_cap_constant_le
#print axioms free_cap_node
#print axioms free_window_cap
#print axioms free_disk_point
#print axioms free_block_cap_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorDisk
