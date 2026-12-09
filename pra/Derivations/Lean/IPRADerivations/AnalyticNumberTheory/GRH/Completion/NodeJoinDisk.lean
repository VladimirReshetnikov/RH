import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinMass

/-!
# The radius-32 cap of the stage-zero self germ for the node-source weights

Notation of `NodeJoinMass`: the grid of the continuation `G = nodeGrid g s₀ c T P`, the fixed anchor
exponent `r`, the kernel grid `gk`, the normalised node-source weights `nodeJoinWeight ν g s₀ c T P`,
the arguments `nodeJoinArgument g s₀ c T P`, `b' = nodeKDen`, `B = nodeNormDen`, `Y = 2 + r + C(x)`
with the uniform centre cap `C(x)`, and the normalisation `ν = nodeNorm g s₀` (independent of the
demand). The self germ is `F(z) = buffer w̃ α d N (0,x) (z) = ∑_(i<N) w̃_i E_(d+1)(z α_i)`.

The proof is that of `FreeNumeratorDisk` verbatim (argument bound `DecayCapDisk.argument_cap`,
exponential majorant `exp_cap`, `DecayCapNode.node_core` with `e = 64u`, `m₁ = 32u + 1`, the square
sum of `DecayCapSum`), with the one-node weight bound `NodeJoinMass.node_stage_weight_decay`, which
reads the density through the uniform cap only:

* `node_cap_constant_le`: `2 X ≤ 2^(binaryLength(32 Y 2^(64u)))`, `X = 4 Y 2^(2(32u+1))`;
* `node_cap_node`: `|w̃_i E_(d+1)(z α_i)| ≤ X b'²/((b'+i)² B)` on `|z| ≤ 32`;
* `node_window_cap`: `|F(z)| ≤ 2 X b'/B` for every degree, every window under the decay guard;
* `node_disk_point`, `node_block_cap_window`: **`cap₀`**, `diskCap F 32 1 K 1` for `ν = nodeNorm g s₀`,
  every degree, every window under the decay guard, every `K ≥ 1`.

Not proved here (explicit hypotheses): `srcF`, the clock floor `v(x) ≤ logMin(s₀)(x)`, `w ≥ 1`,
`v' ≥ 1`, the free margin `2(32u + 2) w ≤ j_k`, the decay guard on the window (paid by
`NodeJoinMass.node_decay_guard_paid`) and `1 ≤ K`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinDisk

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen argumentBody argument_body_at)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid at_stage)
open BlockCoverStage (node_den_stage)
open BlockNodesLift (subst_source)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData buffer_as_nodes node_at)
open DensityUpperCap (bounded_rescale)
open DecayCapSum (square_sum squareTerms)
open DecayCapWindow (decayCost decayRoom decayGuard)
open DecayCapNode (node_core)
open DecayCapMass (norm_arith)
open DecayCapDisk (argument_cap exp_cap cap_envelope_arith subst_decayGuard)
open NodeJoinCap (centreCap)
open NodeJoinGrid (nodeExp nodeGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeKDen subst_nodeKDen nodeNormDen
  subst_nodeNormDen nodeBaseConst nodeLogConst nodeNorm nodeCapEnvelope subst_nodeCapEnvelope node_norm_pow
  nodeIndex node_stage_range node_stage_den_gk node_stage_weight_decay)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The cap -/

/-- `2 X = 32 Y 2^(64u) ≤ 2^(binaryLength …)`. -/
theorem node_cap_constant_le (g : Grid) (s₀ : Inputs) (x : PTm n) :
    Γ ⊢[PRAAx] le (two*nodeCapEnvelope g s₀ x) (pw two (binaryLength (nodeLogConst g s₀ x))) := by
  let Y := nodeBaseConst g s₀ x
  let u := scalarAt g.shiftNumerator x
  let E := pw two (num 64*u)
  have e22 : Γ ⊢[PRAAx] pw two two ≐ two*two := (pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl two))
  have eP : Γ ⊢[PRAAx] pw two (two*(num 32*u+one)) ≐ E*(two*two) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two*(num 32*u+one) ≐ num 64*u+two) (.eqRefl two)).eqTrans
      ((pw_add two (num 64*u) two).eqTrans (congrMul (.eqRefl _) e22))
  have e : Γ ⊢[PRAAx] two*nodeCapEnvelope g s₀ x ≐ num 32*Y*E :=
    (congrMul (.eqRefl two) (congrMul (.eqRefl _) eP)).eqTrans (by ipra_ring)
  exact le_congr e.eqSymm (.eqRefl _) (binary_length_correct (nodeLogConst g s₀ x)).andE₁

/-- **The inverse-square envelope of one node term** `w̃_i E_(d+1)(z α_i)` on `|z| ≤ 32`. -/
theorem node_cap_node (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x z d : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (nodeJoinStage g s₀ c T P) i (pairT zero x))
      (decayRoom (nodeJoinStage g s₀ c T P) (pairT zero x)))
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (inst2 (nodeBody (nodeJoinWeight ν g s₀ c T P) (nodeJoinArgument g s₀ c T P)) i
        (nodeData (succ d) z (pairT zero x)))
      (nodeCapEnvelope g s₀ x*(nodeKDen g s₀ c T P x*nodeKDen g s₀ c T P x))
      ((nodeKDen g s₀ c T P x+i)*(nodeKDen g s₀ c T P x+i)*nodeNormDen ν g s₀ c T P x) := by
  let gk := nodeJoinStage g s₀ c T P
  let y := pairT zero x
  let u := scalarAt g.shiftNumerator x
  let b' := nodeDen gk y
  let a := nodeNum gk i y
  let L := nodeIndex g s₀ c T P i x
  let r := scalarAt (nodeExp g s₀) x
  let cp := centreCap s₀ x
  let bd := nodeDen (stageGrid (nodeGrid g s₀ c T P)) y
  let N2 := pw two (scalarAt ν (sndT y))
  -- the weight
  have m2 : Γ ⊢[PRAAx] le (two*succ (num 32*u+one)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x) := le_congr (by ipra_ring) (.eqRefl _) margin
  have hk := node_stage_weight_decay ν g s₀ c T P i x (succ (num 32*u+one)) srcF clock hw hv m2 guard
  have eQ : Γ ⊢[PRAAx] pw b' (succ (num 32*u+one)) ≐ pw b' (num 32*u+one)*b' := pw_succ b' (num 32*u+one)
  have eA : Γ ⊢[PRAAx] pw a (succ (num 32*u+one)) ≐ pw a (num 32*u+one)*a := pw_succ a (num 32*u+one)
  have hk' := bound_congr (.eqRefl _)
    (congrMul (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl two) eQ) (congrMul (.eqRefl two) eQ))) (.eqRefl one))
    (congrMul (congrMul (.eqRefl _) (congrMul eA eA)) (.eqRefl _)) hk
  -- the argument and the exponential
  have hv' : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator y) :=
    le_congr (.eqRefl _) (at_stage g.shiftDenominator zero x).eqSymm hv
  have eu : Γ ⊢[PRAAx] scalarAt gk.shiftNumerator y ≐ u := at_stage _ zero x
  have hα0 := argument_cap gk i y L hv' (node_stage_range g s₀ c T P i x).andE₁
  have hα : Γ ⊢[PRAAx] bounded (inst2 (nodeJoinArgument g s₀ c T P) i y) (u*L) one := by
    show Γ ⊢[PRAAx] bounded (inst2 (argumentBody gk) i y) (u*L) one
    rw [argument_body_at]
    exact bound_congr (.eqRefl _) (congrMul eu (.eqRefl L)) (.eqRefl _) hα0
  have hzα : Γ ⊢[PRAAx] bounded (qmul z (inst2 (nodeJoinArgument g s₀ c T P) i y)) (num 32*(u*L)) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
      (bounded_product _ _ (num 32) one (u*L) one (le_refl one) (le_refl one) hz hα)
  have hE := GaussianPositiveExponentialMajorant.disk_bound _ (num 32*(u*L)) d hzα
  -- the product
  have ha : Γ ⊢[PRAAx] le one a := le_trans (unit_positive _) (le_add_right _ _)
  have hb : Γ ⊢[PRAAx] le one bd := unit_positive _
  have hN : Γ ⊢[PRAAx] le one N2 := pw_one_le Common.one_le_two _
  have hAa : Γ ⊢[PRAAx] le one (pw a (num 32*u+one)*a) := Common.one_le_mul _ _ (pw_one_le ha (num 32*u+one)) ha
  have hB : Γ ⊢[PRAAx] le one ((bd*((pw a (num 32*u+one)*a)*(pw a (num 32*u+one)*a)))*N2) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hb (Common.one_le_mul _ _ hAa hAa)) hN
  have hprod := bounded_product _ _ _ _ _ one hB (le_refl one) hk' hE
  have hterm := bound_congr (node_at (nodeJoinWeight ν g s₀ c T P) (nodeJoinArgument g s₀ c T P) i (succ d) z y).eqSymm
    (.eqRefl _) (.eqRefl _) hprod
  -- the arithmetic
  have hY : Γ ⊢[PRAAx] le one (two+r+cp) := by ipra_le 1+𝔞 r+𝔞 cp
  have he : Γ ⊢[PRAAx] le (succ (num 64*u)) (two*(num 32*u+one)) := by ipra_le 1
  have hs' : Γ ⊢[PRAAx] le (b'+i) a := add_le_add_left b' (le_add_left i _)
  have core := node_core (two+r+cp) L (pw (num 3) (num 32*(u*L))) (num 64*u) (num 32*u+one) b' a (b'+i) hY
    (exp_cap u L) he (node_stage_range g s₀ c T P i x).andE₂ hs'
  have hs1 : Γ ⊢[PRAAx] le one (b'+i) := le_trans (unit_positive _) (le_add_right _ _)
  have hB' : Γ ⊢[PRAAx] le one ((b'+i)*(b'+i)*(bd*N2)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hs1 hs1) (Common.one_le_mul _ _ hb hN)
  exact bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ hB (le_refl one)) hB' hterm
    (cap_envelope_arith L r cp (pw (num 3) (num 32*(u*L))) (pw b' (num 32*u+one)) b' (b'+i)
      (pw a (num 32*u+one)) a (pw two (two*(num 32*u+one))) bd N2 core)

/-- **The window**: `|F(z)| ≤ 2 X b'/B` for every degree, every window under the decay guard and
every `|z| ≤ 32`. -/
theorem node_window_cap (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x z d : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (nodeJoinStage g s₀ c T P) N (pairT zero x))
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer (nodeJoinWeight ν g s₀ c T P) (nodeJoinArgument g s₀ c T P) d N (pairT zero x)) z)
      (two*nodeCapEnvelope g s₀ x*nodeKDen g s₀ c T P x) (nodeNormDen ν g s₀ c T P x) := by
  have hb : Γ ⊢[PRAAx] le one (nodeKDen g s₀ c T P x) := unit_positive _
  have hB : Γ ⊢[PRAAx] le one (nodeNormDen ν g s₀ c T P x) :=
    Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)
  refine bound_congr (buffer_as_nodes _ _ d N (pairT zero x) z).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine square_sum _ N _ _ _ _ hb hB ?_
  unfold squareTerms
  refine .allI (.impI ?_)
  have srcF' : Γ.map Fm.shift ⊢[PRAAx] source (scalarAt s₀.leftModulus (Syn.shift x)) (scalarAt s₀.twist (Syn.shift x)) := by
    simpa only [Fm.shift, subst_source, subst_scalarAt, Syn.shift] using srcF.shift
  have clock' : Γ.map Fm.shift ⊢[PRAAx] le (scalarAt g.gridClock (Syn.shift x)) (scalarAt s₀.logMin (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, Syn.shift] using clock.shift
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hw.shift
  have hv' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g.shiftDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hv.shift
  have m' : Γ.map Fm.shift ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator (Syn.shift x)+two)*
      scalarAt g.kernelDenominator (Syn.shift x)) (scalarAt g.kernelNumerator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, PTm.subst_mul, PTm.subst_add, LeanProofs.IPRA.PTm.subst_num,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using margin.shift
  have hz' : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift z) (num 32) one := by
    simpa only [Fm.shift, subst_bounded, LeanProofs.IPRA.PTm.subst_num, ConciseIPRA.PTm.subst_zero,
      ConciseIPRA.PTm.subst_succ, Syn.shift] using hz.shift
  have e1 : (Syn.shift (nodeData (succ d) z (pairT zero x)) : PTm (n+1)) =
      nodeData (succ (Syn.shift d)) (Syn.shift z) (pairT zero (Syn.shift x)) := by
    simp only [Syn.shift, subst_nodeData, subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have e0 : (Syn.shift (pairT zero x) : PTm (n+1)) = pairT zero (Syn.shift x) := by simp [Syn.shift]
  have e2 : (Syn.shift (nodeKDen g s₀ c T P x) : PTm (n+1)) = nodeKDen g s₀ c T P (Syn.shift x) := by
    simp only [Syn.shift, subst_nodeKDen]
  have e3 : (Syn.shift (nodeNormDen ν g s₀ c T P x) : PTm (n+1)) = nodeNormDen ν g s₀ c T P (Syn.shift x) := by
    simp only [Syn.shift, subst_nodeNormDen]
  have e4 : (Syn.shift (nodeCapEnvelope g s₀ x) : PTm (n+1)) = nodeCapEnvelope g s₀ (Syn.shift x) := by
    simp only [Syn.shift, subst_nodeCapEnvelope]
  have hk := guard.allOpen.wk.impE Prf.hyp0
  rw [e0] at hk
  rw [e1, e2, e3, e4]
  exact node_cap_node ν g s₀ c T P (var 0) (Syn.shift x) (Syn.shift z) (Syn.shift d) srcF'.wk clock'.wk hw'.wk hv'.wk
    m'.wk hk hz'.wk

/-- **One point of the disk**: `|F(z)| ≤ K` for `ν = nodeNorm g s₀`, `|z| ≤ 32` and `1 ≤ K`. -/
theorem node_disk_point (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x z d K : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (nodeJoinStage g s₀ c T P) N (pairT zero x))
    (hc1 : Γ ⊢[PRAAx] le one K)
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
      d N (pairT zero x)) z) K one := by
  have h := node_window_cap (nodeNorm g s₀) g s₀ c T P N x z d srcF clock hw hv margin guard hz
  have hB : Γ ⊢[PRAAx] le one (nodeNormDen (nodeNorm g s₀) g s₀ c T P x) :=
    Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)
  have a1 := norm_arith (Γ := Γ) _ _ _ _ (scalarAt g.gridClock x) (scalarAt (nodeExp g s₀) x) _
    (node_stage_den_gk g s₀ c T P x) (node_den_stage _ zero x) (node_norm_pow g s₀ x)
    (node_cap_constant_le g s₀ x)
  exact bounded_rescale _ _ _ _ _ hB (le_refl one) h (le_trans a1 (mul_le_mul_right _ hc1))

/-- **`cap₀` on every window**: `diskCap F 32 1 K 1` for `ν = nodeNorm g s₀`, every degree and every
window under the decay guard. -/
theorem node_block_cap_window (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x d K : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (nodeJoinStage g s₀ c T P) N (pairT zero x))
    (hc1 : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] diskCap (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
      d N (pairT zero x)) (num 32) one K one := by
  unfold diskCap
  refine .allI (.impI ?_)
  have srcF' : Γ.map Fm.shift ⊢[PRAAx] source (scalarAt s₀.leftModulus (Syn.shift x)) (scalarAt s₀.twist (Syn.shift x)) := by
    simpa only [Fm.shift, subst_source, subst_scalarAt, Syn.shift] using srcF.shift
  have clock' : Γ.map Fm.shift ⊢[PRAAx] le (scalarAt g.gridClock (Syn.shift x)) (scalarAt s₀.logMin (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, Syn.shift] using clock.shift
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hw.shift
  have hv' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g.shiftDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hv.shift
  have m' : Γ.map Fm.shift ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator (Syn.shift x)+two)*
      scalarAt g.kernelDenominator (Syn.shift x)) (scalarAt g.kernelNumerator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, PTm.subst_mul, PTm.subst_add, LeanProofs.IPRA.PTm.subst_num,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using margin.shift
  have g' : Γ.map Fm.shift ⊢[PRAAx] decayGuard (nodeJoinStage g s₀ c T P) (Syn.shift N) (pairT zero (Syn.shift x)) := by
    simpa only [Fm.shift, subst_decayGuard, subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.shift] using guard.shift
  have hc' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift K) := by
    simpa only [Fm.shift, subst_le, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using hc1.shift
  have e32 : (Syn.shift (num 32 : PTm n) : PTm (n+1)) = num 32 := by simp [Syn.shift]
  have e1 : (Syn.shift (one : PTm n) : PTm (n+1)) = one := by simp [Syn.shift]
  have eB : (Syn.shift (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
      d N (pairT zero x)) : PTm (n+1)) = buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P)
      (nodeJoinArgument g s₀ c T P) (Syn.shift d) (Syn.shift N) (pairT zero (Syn.shift x)) := by
    simp only [Syn.shift, subst_buffer, subst_pairT, ConciseIPRA.PTm.subst_zero]
  rw [eB, e1, e32]
  exact node_disk_point g s₀ c T P _ _ (var 0) _ _ srcF'.wk clock'.wk hw'.wk hv'.wk m'.wk g'.wk hc'.wk Prf.hyp0

#print axioms node_cap_constant_le
#print axioms node_cap_node
#print axioms node_window_cap
#print axioms node_disk_point
#print axioms node_block_cap_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinDisk
