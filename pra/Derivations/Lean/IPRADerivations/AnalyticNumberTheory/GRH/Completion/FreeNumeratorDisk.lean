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
  let Y := freeBaseConst G s₀ c T P x
  let u := scalarAt G.shiftNumerator x
  let E := pw two (num 64*u)
  have e22 : Γ ⊢[PRAAx] pw two two ≐ two*two := (pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl two))
  have eP : Γ ⊢[PRAAx] pw two (two*(num 32*u+one)) ≐ E*(two*two) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two*(num 32*u+one) ≐ num 64*u+two) (.eqRefl two)).eqTrans
      ((pw_add two (num 64*u) two).eqTrans (congrMul (.eqRefl _) e22))
  have e : Γ ⊢[PRAAx] two*freeCapEnvelope G s₀ c T P x ≐ num 32*Y*E :=
    (congrMul (.eqRefl two) (congrMul (.eqRefl _) eP)).eqTrans (by ipra_ring)
  exact le_congr e.eqSymm (.eqRefl _) (binary_length_correct (freeLogConst G s₀ c T P x)).andE₁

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
  let b' := nodeDen gk y
  let a := nodeNum gk i y
  let L := freeNodeIndex G s₀ c T P i x
  let r := scalarAt (freeAnchor G s₀ c T P) x
  let cp := scalarAt (stageGrid (freeGrid G s₀ c T P)).centerPos y
  let bd := nodeDen (stageGrid (freeGrid G s₀ c T P)) y
  let N2 := pw two (scalarAt ν (sndT y))
  -- the weight
  have m2 : Γ ⊢[PRAAx] le (two*succ (num 32*scalarAt G.shiftNumerator x+one)*scalarAt G.kernelDenominator x)
      (scalarAt G.kernelNumerator x) := le_congr (by ipra_ring) (.eqRefl _) margin
  have hk := free_stage_weight_decay ν G s₀ c T P i x (succ (num 32*scalarAt G.shiftNumerator x+one)) hs hw hv m2 guard
  have eQ : Γ ⊢[PRAAx] pw b' (succ (num 32*scalarAt G.shiftNumerator x+one)) ≐
      pw b' (num 32*scalarAt G.shiftNumerator x+one)*b' := pw_succ b' (num 32*scalarAt G.shiftNumerator x+one)
  have eA : Γ ⊢[PRAAx] pw a (succ (num 32*scalarAt G.shiftNumerator x+one)) ≐
      pw a (num 32*scalarAt G.shiftNumerator x+one)*a := pw_succ a (num 32*scalarAt G.shiftNumerator x+one)
  have hk' := bound_congr (.eqRefl _)
    (congrMul (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl two) eQ) (congrMul (.eqRefl two) eQ))) (.eqRefl one))
    (congrMul (congrMul (.eqRefl _) (congrMul eA eA)) (.eqRefl _)) hk
  -- the argument and the exponential
  have hv' : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator y) := hs.andE₂.andE₂.andE₁
  have eu : Γ ⊢[PRAAx] scalarAt gk.shiftNumerator y ≐ scalarAt G.shiftNumerator x := ActualScheduleFamily.at_stage _ zero x
  have hα0 := argument_cap gk i y L hv' (free_stage_node_range G s₀ c T P i x).andE₁
  have hα : Γ ⊢[PRAAx] bounded (inst2 (freeArgument G s₀ c T P) i y) (scalarAt G.shiftNumerator x*L) one := by
    show Γ ⊢[PRAAx] bounded (inst2 (PrimeRemainderDyadicLaplaceQuadrature.argumentBody gk) i y)
      (scalarAt G.shiftNumerator x*L) one
    rw [argument_body_at]
    exact bound_congr (.eqRefl _) (congrMul eu (.eqRefl L)) (.eqRefl _) hα0
  have hzα : Γ ⊢[PRAAx] bounded (qmul z (inst2 (freeArgument G s₀ c T P) i y))
      (num 32*(scalarAt G.shiftNumerator x*L)) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
      (bounded_product _ _ (num 32) one (scalarAt G.shiftNumerator x*L) one (le_refl one) (le_refl one) hz hα)
  have hE := GaussianPositiveExponentialMajorant.disk_bound _ (num 32*(scalarAt G.shiftNumerator x*L)) d hzα
  -- the product
  have ha : Γ ⊢[PRAAx] le one a := le_trans (unit_positive _) (le_add_right _ _)
  have hb : Γ ⊢[PRAAx] le one bd := unit_positive _
  have hN : Γ ⊢[PRAAx] le one N2 := pw_one_le Common.one_le_two _
  have hAa : Γ ⊢[PRAAx] le one (pw a (num 32*scalarAt G.shiftNumerator x+one)*a) :=
    Common.one_le_mul _ _ (pw_one_le ha (num 32*scalarAt G.shiftNumerator x+one)) ha
  have hB : Γ ⊢[PRAAx] le one ((bd*((pw a (num 32*scalarAt G.shiftNumerator x+one)*a)*
      (pw a (num 32*scalarAt G.shiftNumerator x+one)*a)))*N2) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hb (Common.one_le_mul _ _ hAa hAa)) hN
  have hprod := bounded_product _ _ _ _ _ one hB (le_refl one) hk' hE
  have hterm := bound_congr (node_at (freeNormWeight ν G s₀ c T P) (freeArgument G s₀ c T P) i (succ d) z y).eqSymm
    (.eqRefl _) (.eqRefl _) hprod
  -- the arithmetic
  have hY : Γ ⊢[PRAAx] le one (two+r+cp) := by ipra_le 1+𝔞 r+𝔞 cp
  have he : Γ ⊢[PRAAx] le (succ (num 64*scalarAt G.shiftNumerator x)) (two*(num 32*scalarAt G.shiftNumerator x+one)) := by
    ipra_le 1
  have hs' : Γ ⊢[PRAAx] le (b'+i) a := add_le_add_left b' (le_add_left i _)
  have core := node_core (two+r+cp) L (pw (num 3) (num 32*(scalarAt G.shiftNumerator x*L))) (num 64*scalarAt G.shiftNumerator x)
    (num 32*scalarAt G.shiftNumerator x+one) b' a (b'+i) hY (exp_cap (scalarAt G.shiftNumerator x) L) he
    (free_stage_node_range G s₀ c T P i x).andE₂ hs'
  have hs1 : Γ ⊢[PRAAx] le one (b'+i) := le_trans (unit_positive _) (le_add_right _ _)
  have hB' : Γ ⊢[PRAAx] le one ((b'+i)*(b'+i)*(bd*N2)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hs1 hs1) (Common.one_le_mul _ _ hb hN)
  exact bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ hB (le_refl one)) hB' hterm
    (cap_envelope_arith L r cp (pw (num 3) (num 32*(scalarAt G.shiftNumerator x*L)))
      (pw b' (num 32*scalarAt G.shiftNumerator x+one)) b' (b'+i) (pw a (num 32*scalarAt G.shiftNumerator x+one)) a
      (pw two (two*(num 32*scalarAt G.shiftNumerator x+one))) bd N2 core)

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
  have hb : Γ ⊢[PRAAx] le one (freeKDen G s₀ c T P x) := unit_positive _
  have hB : Γ ⊢[PRAAx] le one (freeNormDen ν G s₀ c T P x) :=
    Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)
  refine bound_congr (buffer_as_nodes _ _ d N (pairT zero x) z).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine square_sum _ N _ _ _ _ hb hB ?_
  unfold squareTerms
  refine .allI (.impI ?_)
  have hs' : Γ.map Fm.shift ⊢[PRAAx] sourceReady (stageGrid (freeGrid G s₀ c T P)) (pairT zero (Syn.shift x)) := by
    simpa only [Fm.shift, subst_sourceReady, subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.shift] using hs.shift
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hw.shift
  have hv' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.shiftDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hv.shift
  have m' : Γ.map Fm.shift ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator (Syn.shift x)+two)*
      scalarAt G.kernelDenominator (Syn.shift x)) (scalarAt G.kernelNumerator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, PTm.subst_mul, PTm.subst_add, LeanProofs.IPRA.PTm.subst_num,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using margin.shift
  have hz' : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift z) (num 32) one := by
    simpa only [Fm.shift, subst_bounded, LeanProofs.IPRA.PTm.subst_num, ConciseIPRA.PTm.subst_zero,
      ConciseIPRA.PTm.subst_succ, Syn.shift] using hz.shift
  have e1 : (Syn.shift (nodeData (succ d) z (pairT zero x)) : PTm (n+1)) =
      nodeData (succ (Syn.shift d)) (Syn.shift z) (pairT zero (Syn.shift x)) := by
    simp only [Syn.shift, subst_nodeData, subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have e0 : (Syn.shift (pairT zero x) : PTm (n+1)) = pairT zero (Syn.shift x) := by simp [Syn.shift]
  have e2 : (Syn.shift (freeKDen G s₀ c T P x) : PTm (n+1)) = freeKDen G s₀ c T P (Syn.shift x) := by
    simp only [Syn.shift, subst_freeKDen]
  have e3 : (Syn.shift (freeNormDen ν G s₀ c T P x) : PTm (n+1)) = freeNormDen ν G s₀ c T P (Syn.shift x) := by
    simp only [Syn.shift, subst_freeNormDen]
  have e4 : (Syn.shift (freeCapEnvelope G s₀ c T P x) : PTm (n+1)) = freeCapEnvelope G s₀ c T P (Syn.shift x) := by
    simp only [Syn.shift, subst_freeCapEnvelope]
  have hk := guard.allOpen.wk.impE Prf.hyp0
  rw [e0] at hk
  rw [e1, e2, e3, e4]
  exact free_cap_node ν G s₀ c T P (var 0) (Syn.shift x) (Syn.shift z) (Syn.shift d) hs'.wk hw'.wk hv'.wk m'.wk hk hz'.wk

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
      d N (pairT zero x)) z) K one := by
  have h := free_window_cap (freeLogNorm G s₀ c T P) G s₀ c T P N x z d hs hw hv margin guard hz
  have hB : Γ ⊢[PRAAx] le one (freeNormDen (freeLogNorm G s₀ c T P) G s₀ c T P x) :=
    Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)
  have a1 := norm_arith (Γ := Γ) _ _ _ _ (scalarAt (freeGrid G s₀ c T P).gridClock x) (scalarAt (freeAnchor G s₀ c T P) x) _
    (free_stage_den_gk G s₀ c T P x) (node_den_stage _ zero x) (free_log_norm_pow G s₀ c T P x)
    (free_cap_constant_le G s₀ c T P x)
  exact bounded_rescale _ _ _ _ _ hB (le_refl one) h (le_trans a1 (mul_le_mul_right _ hc1))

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
  refine .allI (.impI ?_)
  have hs' : Γ.map Fm.shift ⊢[PRAAx] sourceReady (stageGrid (freeGrid G s₀ c T P)) (pairT zero (Syn.shift x)) := by
    simpa only [Fm.shift, subst_sourceReady, subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.shift] using hs.shift
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hw.shift
  have hv' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.shiftDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hv.shift
  have m' : Γ.map Fm.shift ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator (Syn.shift x)+two)*
      scalarAt G.kernelDenominator (Syn.shift x)) (scalarAt G.kernelNumerator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, PTm.subst_mul, PTm.subst_add, LeanProofs.IPRA.PTm.subst_num,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using margin.shift
  have g' : Γ.map Fm.shift ⊢[PRAAx] decayGuard (freeStage G s₀ c T P) (Syn.shift N) (pairT zero (Syn.shift x)) := by
    simpa only [Fm.shift, subst_decayGuard, subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.shift] using guard.shift
  have hc' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift K) := by
    simpa only [Fm.shift, subst_le, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using hc1.shift
  have e32 : (Syn.shift (num 32 : PTm n) : PTm (n+1)) = num 32 := by simp [Syn.shift]
  have e1 : (Syn.shift (one : PTm n) : PTm (n+1)) = one := by simp [Syn.shift]
  have eB : (Syn.shift (buffer (freeNormWeight (freeLogNorm G s₀ c T P) G s₀ c T P) (freeArgument G s₀ c T P)
      d N (pairT zero x)) : PTm (n+1)) = buffer (freeNormWeight (freeLogNorm G s₀ c T P) G s₀ c T P)
      (freeArgument G s₀ c T P) (Syn.shift d) (Syn.shift N) (pairT zero (Syn.shift x)) := by
    simp only [Syn.shift, subst_buffer, subst_pairT, ConciseIPRA.PTm.subst_zero]
  rw [eB, e1, e32]
  exact free_disk_point G s₀ c T P _ _ (var 0) _ _ hs'.wk hw'.wk hv'.wk m'.wk g'.wk hc'.wk Prf.hyp0

#print axioms free_cap_constant_le
#print axioms free_cap_node
#print axioms free_window_cap
#print axioms free_disk_point
#print axioms free_block_cap_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorDisk
