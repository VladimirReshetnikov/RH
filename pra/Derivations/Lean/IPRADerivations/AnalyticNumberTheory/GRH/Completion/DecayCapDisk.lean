import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotChain
import IPRADerivations.Analysis.Exponential.PositiveAxis.GaussianPositiveExponentialMajorant

/-!
# The radius-32 cap of the stage-zero self germ under the decaying kernel bound

Notation of `DecayCapMass`: the anchored stage zero of `G` at `y = (0, x)`, the normalised weights
`w̃_i`, the arguments `α_i = (u/v') logPoint(a_i, b', m', H)` of the kernel grid
(`joinArgument G s₀ c T P`), `b' = 2^(v+r)` (`kDen`), `B = b 2^ν` (`normDen`),
`Y = 2 + r + c₊` (`baseConst`) and the dyadic index `L_i` of the node (`DecayCapNode.nodeIndex`).
The self germ of the stage zero is the Taylor polynomial of degree `d` of the normalised
quadrature over a window `N`,

  `F(z) = buffer w̃ α d N y (z) = ∑_(i<N) w̃_i E_(d+1)(z α_i)`  (`FinitePolePilotTail.buffer_as_nodes`).

## The node

On `|z| ≤ 32`:

* `|α_i| ≤ u L_i` (`argument_cap`: `a_i ≤ 2^(L_i) b'` gives the harmonic logarithm
  `ℓ ≤ L_i H!` by `DensityUpperCap.fractional_log_cap`, and `v' ≥ 1`), so `|z α_i| ≤ 32 u L_i`;
* `|E_(d+1)(z α_i)| ≤ 3^(32 u L_i)` for every degree `d`
  (`GaussianPositiveExponentialMajorant.disk_bound`), and `3^(32 u L) ≤ (2^L)^(64u)` (`exp_cap`);
* with the decay exponent `m = 32u + 2` (margin `2(32u + 2) ≤ T u`, i.e. `σ₀ = T u ≥ 64u + 4`)
  `DecayCapNode.node_core` with `e = 64u`, `m₁ = 32u + 1` absorbs both the exponential and the
  density's log range:

    `|w̃_i E_(d+1)(z α_i)| ≤ X b'²/((b'+i)² B)`,   `X = 4 Y 2^(64u+2)`     (`cap_node`).

## The cap

`DecayCapSum.square_sum` sums the envelope over the window: `|F(z)| ≤ 2 X b'/B = 2X 2^r/2^ν`, and
`2X = 32 Y 2^(64u)`, so for `ν = logNorm` (`DecayCapMass`) `|F(z)| ≤ 1 ≤ c(x)`:

* `window_cap`: `|F(z)| ≤ 2 X b'/B` for every degree, every window under the decay guard and
  every `|z| ≤ 32`;
* `disk_point`: `|F(z)| ≤ K` for one point `|z| ≤ 32`, `ν = logNorm` and any cap `K ≥ 1`;
* `block_cap_window`: **`cap₀`**: `diskCap F 32 1 K 1` for `ν = logNorm`, every degree `d`, every
  window `N` under the decay guard on `N` and every `K ≥ 1` (in `DecayCapJoin` it is put in the exact
  form of the hypothesis `cap₀` of `InitialGermJoin.join_zero_germ_inputs`, with the guard paid).

Proved here, as object derivations for free terms: the above, and `argument_cap`, `exp_cap`,
`cap_envelope_arith`, `cap_constant_le`, `cap_node`.

Not proved here (explicit hypotheses): `sourceReady` of the density grid (it follows from the
source hypotheses of the consumer, `DecayCapMass.stage_ready`), `w ≥ 1`, `v ≥ 1`, the margin
`2(32u + 2) ≤ T u` (satisfiable: `DecayCapWindow.margin_of_stages`, `T ≥ 68`, `u ≥ 1`), the decay
guard on the window (paid in `DecayCapJoin`) and the cap floor `1 ≤ K`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapDisk

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel argument argument_body_at meshScale
  sourceReady subst_sourceReady)
open PrimeRemainderDyadicLaplaceLogNode (logPoint)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid)
open ActualScheduleClock (degreeProgram)
open BlockCoverStage (node_den_stage)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open ChartRecentringGuard (constantCap)
open ContinuationAssembly (saturatedGrid contDemand firstDemand)
open OneBlockRows (oneOrder)
open OneBlockJoin (joinBound joinInputs joinGrid joinAnchor joinStage joinArgument joinWindowProgram joinWindow)
open OneBlockNodesClocks (kernelGrid logInputs)
open NormalisedJoinPole (normJoinWeight)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTail (nodeBody nodeData subst_nodeData buffer_as_nodes node_at)
open DensityUpperCap (bounded_rescale fractional_log_cap)
open DecayCapSum (square_sum squareTerms)
open DecayCapWindow (decayCost decayRoom decayGuard payStage payWindow decayGrid decay_guard_paid)
open DecayCapNode (nodeIndex node_core stage_weight_decay stage_den_gk stage_node_range)
open DecayCapMass (kDen subst_kDen normDen subst_normDen baseConst subst_baseConst logConst logNorm
  log_norm_pow norm_arith stage_ready)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

ipra_subst DecayCapWindow.decayGuard [Syn.subst_shift, Syn.shift_subst, DecayCapWindow.subst_decayCost,
  DecayCapWindow.subst_decayRoom]

/-! ### The argument and the exponential -/

/-- **The argument of a node**: `|α_i| ≤ u L` when `a_i ≤ 2^L b'` and `v' ≥ 1`. -/
theorem argument_cap (g : Grid) (i y L : PTm n) (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator y))
    (hL : Γ ⊢[PRAAx] le (nodeNum g i y) (pw two L*nodeDen g y)) :
    Γ ⊢[PRAAx] bounded (argument g i y) (scalarAt g.shiftNumerator y*L) one :=
  let u := scalarAt g.shiftNumerator y
  let v := scalarAt g.shiftDenominator y
  let a := nodeNum g i y
  let b := nodeDen g y
  let m := meshScale g y
  let F := fact (scalarAt g.source.horizon y)
  let fl := PrimeRemainderFractionalHarmonicLog.fractionalLog a b m F
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ hv hF) (le_refl one)
    (bounded_product _ _ u v fl F hv hF (radius_bounded u v hv) (radius_bounded fl F hF))
    (by ipra_le 𝔞 u*sl (fractional_log_cap a b m F L (unit_positive _)
        (Common.one_le_mul _ _ (by ipra_le 3) (unit_positive _)) hL)+𝔞 u*𝔞 L*𝔞 F*sl hv)

/-- `3^(32 u L) ≤ (2^L)^(64 u)`. -/
theorem exp_cap (u L : PTm n) :
    Γ ⊢[PRAAx] le (pw (num 3) (num 32*(u*L))) (pw (pw two L) (num 64*u)) :=
  le_congr (.eqRefl _)
    (((pw_mul_bases two two _).eqTrans (pw_add two _ _).eqSymm).eqTrans
      ((congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 32*(u*L)+num 32*(u*L) ≐ L*(num 64*u)) (.eqRefl two)).eqTrans
        (pw_pow two L (num 64*u)).eqSymm))
    (pw_le_pw (num 32*(u*L)) (by ipra_le 1))

/-! ### Arithmetic -/

/-- The rescaling of the node bound (with the exponential factor `G`) to the envelope. -/
theorem cap_envelope_arith (L r c G Q b s Am a TK bd N2 : PTm n)
    (core : Γ ⊢[PRAAx] le ((two+r+c+L)*G*(Q*Q)*(s*s)) ((two+r+c)*TK*(Am*Am)*(a*a))) :
    Γ ⊢[PRAAx] le (((((two+(L+r)+c)*((two*(Q*b))*(two*(Q*b))))*one)*G)*(s*s*(bd*N2)))
      ((num 4*(two+r+c)*TK)*(b*b)*(((bd*((Am*a)*(Am*a)))*N2)*one)) := by
  ipra_le 4*𝔞 b*𝔞 b*𝔞 bd*𝔞 N2*sl core

/-- The cap envelope `X = 4 Y 2^(2(32u+1))`. -/
def capEnvelope (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  num 4*baseConst G s₀ c T P x*pw two (two*(num 32*scalarAt G.shiftNumerator x+one))
ipra_subst capEnvelope [subst_baseConst, subst_scalarAt]

/-- `2 X = 32 Y 2^(64u) ≤ 2^(binaryLength …)`. -/
theorem cap_constant_le (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (two*capEnvelope G s₀ c T P x) (pw two (binaryLength (logConst G s₀ c T P x))) := by
  have e : Γ ⊢[PRAAx] two*capEnvelope G s₀ c T P x ≐ logConst G s₀ c T P x := by
    unfold capEnvelope logConst
    ipra_rw! [congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two*(num 32*scalarAt G.shiftNumerator x+one) ≐ num 64*scalarAt G.shiftNumerator x+two) (.eqRefl two),
      pw_add two _ two, pw_succ two one, pw_one two]
  exact le_congr e.eqSymm (.eqRefl _) (binary_length_correct (logConst G s₀ c T P x)).andE₁

/-! ### One node -/

/-- **The inverse-square envelope of one node term** `w̃_i E_(d+1)(z α_i)` on `|z| ≤ 32`
(decay exponent `m = 32u + 2`). -/
theorem cap_node (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x z d : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator x+two)) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (joinStage G s₀ c T P) i (pairT zero x))
      (decayRoom (joinStage G s₀ c T P) (pairT zero x)))
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (inst2 (nodeBody (normJoinWeight ν G s₀ c T P) (joinArgument G s₀ c T P)) i
        (nodeData (succ d) z (pairT zero x)))
      (capEnvelope G s₀ c T P x*(kDen G s₀ c T P x*kDen G s₀ c T P x))
      ((kDen G s₀ c T P x+i)*(kDen G s₀ c T P x+i)*normDen ν G s₀ c T P x) := by
  let gk := joinStage G s₀ c T P
  let y := pairT zero x
  let b' := nodeDen gk y
  let a := nodeNum gk i y
  let L := nodeIndex G s₀ c T P i x
  let r := scalarAt (joinAnchor G s₀ c T P) x
  let cp := scalarAt (stageGrid (joinGrid G s₀ c T P)).centerPos y
  let bd := nodeDen (stageGrid (joinGrid G s₀ c T P)) y
  let N2 := pw two (scalarAt ν (sndT y))
  let u := scalarAt G.shiftNumerator x
  let m₁ := num 32*u+one
  -- the weight
  have hk := stage_weight_decay ν G s₀ c T P i x (succ m₁) hs hw hv
    (le_congr (by dsimp only [u, m₁]; ipra_ring) (.eqRefl _) margin) guard
  ipra_rw [pw_succ b' m₁, pw_succ a m₁] at hk using [subst_bounded]
  -- the argument and the exponential
  have hα : Γ ⊢[PRAAx] bounded (inst2 (joinArgument G s₀ c T P) i y) (u*L) one := by
    show Γ ⊢[PRAAx] bounded (inst2 (PrimeRemainderDyadicLaplaceQuadrature.argumentBody gk) i y) (u*L) one
    rw [argument_body_at]
    exact bound_congr (.eqRefl _) (congrMul (ActualScheduleFamily.at_stage _ zero x) (.eqRefl L)) (.eqRefl _)
      (argument_cap gk i y L hs.andE₂.andE₂.andE₁ (stage_node_range G s₀ c T P i x).andE₁)
  have hE := GaussianPositiveExponentialMajorant.disk_bound _ (num 32*(u*L)) d
    (bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
      (bounded_product _ _ (num 32) one (u*L) one (le_refl one) (le_refl one) hz hα))
  -- the product
  have ha : Γ ⊢[PRAAx] le one a := le_trans (unit_positive _) (le_add_right _ _)
  have hb : Γ ⊢[PRAAx] le one bd := unit_positive _
  have hB : Γ ⊢[PRAAx] le one ((bd*((pw a m₁*a)*(pw a m₁*a)))*N2) := by ipra_pos [ha, hb]
  have hterm := bound_congr (node_at (normJoinWeight ν G s₀ c T P) (joinArgument G s₀ c T P) i (succ d) z y).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_product _ _ _ _ _ one hB (le_refl one) hk hE)
  -- the arithmetic
  have core := node_core (Γ := Γ) (two+r+cp) L (pw (num 3) (num 32*(u*L))) (num 64*u) m₁ b' a (b'+i) (by ipra_pos)
    (exp_cap u L) (by dsimp only [m₁]; ipra_le 1) (stage_node_range G s₀ c T P i x).andE₂ (add_le_add_left b' (le_add_left i _))
  have hs1 : Γ ⊢[PRAAx] le one (b'+i) := le_trans (unit_positive _) (le_add_right _ _)
  have hB' : Γ ⊢[PRAAx] le one ((b'+i)*(b'+i)*(bd*N2)) := by ipra_pos [hs1, hb]
  exact bounded_rescale _ _ _ _ _ (by ipra_pos [hB]) hB' hterm
    (cap_envelope_arith L r cp (pw (num 3) (num 32*(u*L))) (pw b' m₁) b' (b'+i) (pw a m₁) a (pw two (two*m₁)) bd N2 core)

/-! ### The window and the disk -/

/-- **The window**: `|F(z)| ≤ 2 X b'/B` for every degree, every window under the decay guard and
every `|z| ≤ 32`. -/
theorem window_cap (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x z d : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator x+two)) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (joinStage G s₀ c T P) N (pairT zero x))
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer (normJoinWeight ν G s₀ c T P) (joinArgument G s₀ c T P) d N (pairT zero x)) z)
      (two*capEnvelope G s₀ c T P x*kDen G s₀ c T P x) (normDen ν G s₀ c T P x) := by
  refine bound_congr (buffer_as_nodes _ _ d N (pairT zero x) z).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine square_sum _ N _ _ _ _ (unit_positive _) (Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)) ?_
  unfold squareTerms
  ipra_enter [hi] with [hs, hw, hv, margin, hz] using
    [subst_sourceReady, subst_scalarAt, subst_bounded, subst_nodeData, subst_kDen, subst_normDen, subst_capEnvelope, LeanProofs.IPRA.PTm.subst_num]
  exact cap_node ν G s₀ c T P (var 0) (Syn.shift x) (Syn.shift z) (Syn.shift d) hs hw hv margin
    (by simpa only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_zero] using guard.allOpen.wk.impE hi) hz

/-- **One point of the disk**: `|F(z)| ≤ c(x)` for `ν = logNorm`, `|z| ≤ 32` and `1 ≤ c(x)`. -/
theorem disk_point (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x z d K : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator x+two)) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (joinStage G s₀ c T P) N (pairT zero x))
    (hc1 : Γ ⊢[PRAAx] le one K)
    (hz : Γ ⊢[PRAAx] bounded z (num 32) one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer (normJoinWeight (logNorm G s₀ c T P) G s₀ c T P) (joinArgument G s₀ c T P)
      d N (pairT zero x)) z) K one :=
  bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _))
    (le_refl one) (window_cap _ G s₀ c T P N x z d hs hw hv margin guard hz)
    (le_trans (norm_arith _ _ _ _ _ (scalarAt (joinAnchor G s₀ c T P) x) _ (stage_den_gk G s₀ c T P x)
      (node_den_stage _ zero x) (log_norm_pow G s₀ c T P x) (cap_constant_le G s₀ c T P x)) (mul_le_mul_right _ hc1))

/-- **`cap₀` on every window**: `diskCap F 32 1 c(x) 1` for `ν = logNorm`, every degree `d` and
every window `N` under the decay guard. -/
theorem block_cap_window (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x d K : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt G.shiftNumerator x+two)) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (joinStage G s₀ c T P) N (pairT zero x))
    (hc1 : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] diskCap (buffer (normJoinWeight (logNorm G s₀ c T P) G s₀ c T P) (joinArgument G s₀ c T P)
      d N (pairT zero x)) (num 32) one K one := by
  unfold diskCap
  ipra_enter [hz] with [hs, hw, hv, margin, guard, hc1] using
    [subst_sourceReady, subst_scalarAt, subst_decayGuard, subst_buffer, LeanProofs.IPRA.PTm.subst_num]
  exact disk_point G s₀ c T P _ _ (var 0) _ _ hs hw hv margin guard hc1 hz

#print axioms argument_cap
#print axioms exp_cap
#print axioms cap_node
#print axioms window_cap
#print axioms disk_point
#print axioms block_cap_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapDisk
