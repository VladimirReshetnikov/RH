import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapNode

/-!
# The normalised stage-zero mass under the decaying kernel bound: the logarithmic normalisation

Notation of `DecayCapNode`: the anchored stage zero of `G` at `y = (0, x)`, the density grid
`gd = stageGrid (joinGrid G s₀ c T P)` with denominator `b = 2^v`, the kernel grid
`gk = joinStage G s₀ c T P` with denominator `b' = 2^(v+r)` (`kDen`), the anchor exponent `r`,
the stored positive centre `c₊` of `gd` and `Y = 2 + r + c₊` (`baseConst`), the normalised weights
`w̃_i` (`normJoinWeight ν G s₀ c T P`) and `B = b 2^ν` (`normDen`).

## The mass

With the decay exponent `m = 2` (margin `4 ≤ T u`) every node `i` of every window `N` under the
decay guard satisfies the inverse-square envelope

  `|w̃_i| ≤ X b'²/((b'+i)² B)`,   `X = 4 Y 2^2`          (`mass_node`),

so by `DecayCapSum.square_sum`

  `|∑_(i<N) w̃_i| ≤ 2 X b'/B = 2 X 2^r/2^ν`              (`window_mass`),

for EVERY window length `N` (no dependence on the number of doublings `D` of the window).

## The logarithmic normalisation

`logNorm G s₀ c T P = r + binaryLength(32 Y 2^(64u))` (`u` the shift numerator; the factor
`2^(64u)` is the room the radius-32 cap of `DecayCapDisk` needs, and it costs `64u` bits). With
`ν = logNorm` the mass is at most `1` (`block_mass_window`), and `block_mass` is the same on the
consumer stage with the decay guard paid by `DecayCapWindow.decay_guard_paid` (no kernel
hypothesis).

**Comparison with `DensityUpperJoin.massNorm`.** `massNorm = r + D + binaryLength((2 + L + c₊) K)`
with the window log range `L = r + D + 1` and the uniform kernel cap `K = 4`
(`KernelCapPaid.norm_mass_upper_paid`), where `D` is the number of doublings of the stage-zero
window. `logNorm = r + binaryLength(32 (2 + r + c₊)) + 64u` (up to one bit): the `D` doublings of
the window are summed geometrically by the decay instead of being counted, so `logNorm` is smaller
than `massNorm` by about `D` bits (minus the constant `64u + 4`), and it does not grow with the
demand `p` (which drives `D`). Both are `r + O(log(r + c₊))` in the anchor and the centre.

Proved here, as object derivations for free terms:

* `mass_envelope_arith`, `two_pow_two`, `norm_arith`, `mass_constant_le`: arithmetic;
* `mass_node`: the inverse-square envelope of one normalised weight (margin `4 ≤ T u`);
* `window_mass`: the window sum `≤ 2X b'/B` for every window `N` under the decay guard;
* `logNorm`, `log_norm_at`: the normalisation program and its reading;
* `stage_ready`: `sourceReady gd y` from the source hypotheses (i) of the consumer;
* `block_mass_window`: **the normalised mass at most `1` for `ν = logNorm`**, any window, under
  the decay guard;
* `block_mass`: the same on the consumer stage `payStage (decayGrid g s₀ c T P)` and its window,
  with the decay guard discharged.

Not proved here (explicit hypotheses): the source hypotheses `srcF`, `srcG`, `unitAtNodes`,
`scalar`, `hv` (as in `NormalisedJoinTop`), `w ≥ 1`, and the margin `4 ≤ T u` (the kernel
exponent `σ₀ = T u` of the stage zero is at least `4`; on the join grid it holds as soon as
`T u ≥ 4`, e.g. `T ≥ 4`, `u ≥ 1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel sourceReady subst_sourceReady)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid source_ready_stage)
open BlockCoverStage (node_den_stage)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open ContinuationAssembly (saturatedGrid)
open OneBlockRows (oneOrder one_block_inputs)
open OneBlockJoin (joinBound joinInputs joinGrid joinAnchor joinStage joinWindow)
open OneBlockNodesClocks (kernelGrid logInputs)
open NormalisedJoinPole (normJoinWeight)
open DensityUpperCap (bounded_rescale)
open DecayCapSum (square_sum squareTerms)
open DecayCapWindow (decayCost decayRoom decayGuard payStage payWindow decayGrid decay_guard_paid)
open DecayCapNode (nodeIndex node_core stage_weight_decay stage_den_gk stage_node_range pw_double)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The data of the stage zero, as functions of the datum -/

/-- The kernel denominator `b' = 2^(v+r)` of the anchored stage zero. -/
def kDen (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  nodeDen (joinStage G s₀ c T P) (pairT zero x)
ipra_subst kDen [nodeDen, subst_scalarAt]

/-- The normalised denominator `B = b 2^ν`. -/
def normDen (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  nodeDen (stageGrid (joinGrid G s₀ c T P)) (pairT zero x)*pw two (scalarAt ν (sndT (pairT zero x)))
ipra_subst normDen [nodeDen, subst_scalarAt]

/-- The base constant `Y = 2 + r + c₊`. -/
def baseConst (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  two+scalarAt (joinAnchor G s₀ c T P) x+scalarAt (stageGrid (joinGrid G s₀ c T P)).centerPos (pairT zero x)
ipra_subst baseConst [subst_scalarAt]

/-- The mass envelope `X = 4 Y 2^2`. -/
def massEnvelope (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  num 4*baseConst G s₀ c T P x*pw two (two*one)
ipra_subst massEnvelope [subst_baseConst]

/-! ### Arithmetic -/

/-- The rescaling of the node bound to the inverse-square envelope. -/
theorem mass_envelope_arith (L r c Q b s Am a TK bd N2 : PTm n)
    (core : Γ ⊢[PRAAx] le ((two+r+c+L)*one*(Q*Q)*(s*s)) ((two+r+c)*TK*(Am*Am)*(a*a))) :
    Γ ⊢[PRAAx] le ((((two+(L+r)+c)*((two*(Q*b))*(two*(Q*b))))*one)*(s*s*(bd*N2)))
      ((num 4*(two+r+c)*TK)*(b*b)*((bd*((Am*a)*(Am*a)))*N2)) := by
  ipra_le 4*𝔞 b*𝔞 b*𝔞 bd*𝔞 N2*sl core

/-- `2^(2·1) = 2 · 2`. -/
theorem two_pow_two : Γ ⊢[PRAAx] pw two (two*one : PTm n) ≐ two*two :=
  (pw_double two one).eqTrans (congrMul (pw_one two) (pw_one two))

/-- The final comparison `2 X b' ≤ b 2^ν` from `b' = 2^(v+r)`, `b = 2^v`, `2^ν = 2^(r+Λ)` and
`2X ≤ 2^Λ`. -/
theorem norm_arith (X b' bd N2 v r Λ : PTm n) (eb' : Γ ⊢[PRAAx] b' ≐ pw two (v+r)) (ebd : Γ ⊢[PRAAx] bd ≐ pw two v)
    (eN : Γ ⊢[PRAAx] N2 ≐ pw two (r+Λ)) (hX : Γ ⊢[PRAAx] le (two*X) (pw two Λ)) :
    Γ ⊢[PRAAx] le ((two*X*b')*one) (one*(bd*N2)) := by
  have e1 : Γ ⊢[PRAAx] pw two Λ*pw two (v+r) ≐ one*(bd*N2) :=
    (congrMul (.eqRefl _) (pw_add two v r)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] pw two Λ*(pw two v*pw two r) ≐ one*(pw two v*(pw two r*pw two Λ))).eqTrans
        (congrMul (.eqRefl one) (congrMul ebd.eqSymm ((pw_add two r Λ).eqSymm.eqTrans eN.eqSymm))))
  have e0 : Γ ⊢[PRAAx] two*X*pw two (v+r) ≐ (two*X*b')*one :=
    (congrMul (.eqRefl _) eb'.eqSymm).eqTrans (Common.mul_one_right _).eqSymm
  exact le_congr e0 e1 (mul_le_mul_right (pw two (v+r)) hX)

/-! ### One node -/

/-- **The inverse-square envelope of one normalised weight** (decay exponent `m = 2`). -/
theorem mass_node (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*two) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (joinStage G s₀ c T P) i (pairT zero x))
      (decayRoom (joinStage G s₀ c T P) (pairT zero x))) :
    Γ ⊢[PRAAx] bounded (inst2 (normJoinWeight ν G s₀ c T P) i (pairT zero x))
      (massEnvelope G s₀ c T P x*(kDen G s₀ c T P x*kDen G s₀ c T P x))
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
  have m2 : Γ ⊢[PRAAx] le (two*succ one) (scalarAt T x*scalarAt G.shiftNumerator x) := margin
  have hk := stage_weight_decay ν G s₀ c T P i x (succ one) hs hw hv m2 guard
  have eQ : Γ ⊢[PRAAx] pw b' (succ one) ≐ pw b' one*b' := pw_succ b' one
  have eA : Γ ⊢[PRAAx] pw a (succ one) ≐ pw a one*a := pw_succ a one
  have hk' := bound_congr (.eqRefl _)
    (congrMul (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl two) eQ) (congrMul (.eqRefl two) eQ))) (.eqRefl one))
    (congrMul (congrMul (.eqRefl _) (congrMul eA eA)) (.eqRefl _)) hk
  have hY : Γ ⊢[PRAAx] le one (two+r+cp) := by ipra_le 1+𝔞 r+𝔞 cp
  have hG : Γ ⊢[PRAAx] le one (pw (pw two L) zero) := le_congr (.eqRefl _) (pw_zero _).eqSymm (le_refl one)
  have he : Γ ⊢[PRAAx] le (succ zero) (two*one) := by ipra_le 1
  have hs' : Γ ⊢[PRAAx] le (b'+i) a := add_le_add_left b' (le_add_left i _)
  have core := node_core (two+r+cp) L one zero one b' a (b'+i) hY hG he (stage_node_range G s₀ c T P i x).andE₂ hs'
  have ha : Γ ⊢[PRAAx] le one a := le_trans (unit_positive _) (le_add_right _ _)
  have hb : Γ ⊢[PRAAx] le one bd := unit_positive _
  have hN : Γ ⊢[PRAAx] le one N2 := pw_one_le Common.one_le_two _
  have hAa : Γ ⊢[PRAAx] le one (pw a one*a) := Common.one_le_mul _ _ (pw_one_le ha one) ha
  have hB : Γ ⊢[PRAAx] le one ((bd*((pw a one*a)*(pw a one*a)))*N2) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hb (Common.one_le_mul _ _ hAa hAa)) hN
  have hs1 : Γ ⊢[PRAAx] le one (b'+i) := le_trans (unit_positive _) (le_add_right _ _)
  have hB' : Γ ⊢[PRAAx] le one ((b'+i)*(b'+i)*(bd*N2)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hs1 hs1) (Common.one_le_mul _ _ hb hN)
  have res := bounded_rescale _ _ _ _ _ hB hB' hk'
    (mass_envelope_arith L r cp (pw b' one) b' (b'+i) (pw a one) a (pw two (two*one)) bd N2 core)
  exact res

/-! ### The window -/

/-- **The window sum**: `|∑_(i<N) w̃_i| ≤ 2 X b'/B` for every window `N` under the decay guard. -/
theorem window_mass (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*two) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (joinStage G s₀ c T P) N (pairT zero x)) :
    Γ ⊢[PRAAx] bounded (sum (normJoinWeight ν G s₀ c T P) N (pairT zero x))
      (two*massEnvelope G s₀ c T P x*kDen G s₀ c T P x) (normDen ν G s₀ c T P x) := by
  have hb : Γ ⊢[PRAAx] le one (kDen G s₀ c T P x) := unit_positive _
  have hB : Γ ⊢[PRAAx] le one (normDen ν G s₀ c T P x) :=
    Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)
  refine square_sum _ N _ _ _ _ hb hB ?_
  unfold squareTerms
  refine .allI (.impI ?_)
  have hs' : Γ.map Fm.shift ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero (Syn.shift x)) := by
    simpa only [Fm.shift, subst_sourceReady, subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.shift] using hs.shift
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hw.shift
  have hv' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt G.shiftDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hv.shift
  have m' : Γ.map Fm.shift ⊢[PRAAx] le (two*two) (scalarAt T (Syn.shift x)*scalarAt G.shiftNumerator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, PTm.subst_mul, ConciseIPRA.PTm.subst_zero,
      ConciseIPRA.PTm.subst_succ, Syn.shift] using margin.shift
  have e1 : (Syn.shift (pairT zero x) : PTm (n+1)) = pairT zero (Syn.shift x) := by simp [Syn.shift]
  have e2 : (Syn.shift (kDen G s₀ c T P x) : PTm (n+1)) = kDen G s₀ c T P (Syn.shift x) := by
    simp only [Syn.shift, subst_kDen]
  have e3 : (Syn.shift (normDen ν G s₀ c T P x) : PTm (n+1)) = normDen ν G s₀ c T P (Syn.shift x) := by
    simp only [Syn.shift, subst_normDen]
  have e4 : (Syn.shift (massEnvelope G s₀ c T P x) : PTm (n+1)) = massEnvelope G s₀ c T P (Syn.shift x) := by
    simp only [Syn.shift, subst_massEnvelope]
  have hk := guard.allOpen.wk.impE Prf.hyp0
  rw [e1] at hk
  rw [e1, e2, e3, e4]
  exact mass_node ν G s₀ c T P (var 0) (Syn.shift x) hs'.wk hw'.wk hv'.wk m'.wk hk

/-! ### The logarithmic normalisation -/

/-- The constant `32 Y 2^(64u)` of the normalisation. -/
def logConst (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  num 32*baseConst G s₀ c T P x*pw two (num 64*scalarAt G.shiftNumerator x)
ipra_subst logConst [subst_baseConst, subst_scalarAt]

/-- The exponent `r + binaryLength(32 Y 2^(64u))`. -/
def logExponent (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  scalarAt (joinAnchor G s₀ c T P) x+binaryLength (logConst G s₀ c T P x)
ipra_subst logExponent [subst_scalarAt, subst_binaryLength, subst_logConst]

/-- **The logarithmic normalisation program** `ν = r + binaryLength(32 (2 + r + c₊) 2^(64u))`. -/
def logNorm (G : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 := logExponent G s₀ c T P (var 0)

theorem log_norm_at (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    scalarAt (logNorm G s₀ c T P) x = logExponent G s₀ c T P x := by
  show Syn.subst (fun _ => x) (logExponent G s₀ c T P (var 0)) = _
  simp only [subst_logExponent, Syn.subst_var]

/-- `2^ν = 2^(r + Λ)` at the stage datum for `ν = logNorm`. -/
theorem log_norm_pow (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] pw two (scalarAt (logNorm G s₀ c T P) (sndT (pairT zero x))) ≐
      pw two (scalarAt (joinAnchor G s₀ c T P) x+binaryLength (logConst G s₀ c T P x)) := by
  have e : Γ ⊢[PRAAx] scalarAt (logNorm G s₀ c T P) (sndT (pairT zero x)) ≐ scalarAt (logNorm G s₀ c T P) x :=
    Prf.eqCongr (logNorm G s₀ c T P) fun _ => snd_pair _ _
  rw [log_norm_at G s₀ c T P x] at e
  exact congrAp2 powF e (.eqRefl two)

/-- `2 X ≤ 32 Y 2^(64u) ≤ 2^(binaryLength …)` for the mass envelope. -/
theorem mass_constant_le (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (two*massEnvelope G s₀ c T P x) (pw two (binaryLength (logConst G s₀ c T P x))) := by
  let Y := baseConst G s₀ c T P x
  let E := pw two (num 64*scalarAt G.shiftNumerator x)
  have h1 : Γ ⊢[PRAAx] le one E := pw_one_le Common.one_le_two _
  have h : Γ ⊢[PRAAx] le (two*(num 4*Y*(two*two))) (num 32*Y*E) := by ipra_le 32*𝔞 Y*sl h1
  have e : Γ ⊢[PRAAx] two*(num 4*Y*(two*two)) ≐ two*massEnvelope G s₀ c T P x :=
    congrMul (.eqRefl two) (congrMul (.eqRefl _) two_pow_two.eqSymm)
  exact le_trans (le_congr e (.eqRefl _) h) (binary_length_correct _).andE₁

/-- **The normalised stage-zero mass is at most `1`** for `ν = logNorm`, on every window under the
decay guard. -/
theorem block_mass_window (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (N x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*two) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] decayGuard (joinStage G s₀ c T P) N (pairT zero x)) :
    Γ ⊢[PRAAx] bounded (sum (normJoinWeight (logNorm G s₀ c T P) G s₀ c T P) N (pairT zero x)) one one := by
  have h := window_mass (logNorm G s₀ c T P) G s₀ c T P N x hs hw hv margin guard
  have hB : Γ ⊢[PRAAx] le one (normDen (logNorm G s₀ c T P) G s₀ c T P x) :=
    Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)
  exact bounded_rescale _ _ _ _ _ hB (le_refl one) h
    (norm_arith _ _ _ _ (scalarAt (joinGrid G s₀ c T P).gridClock x) (scalarAt (joinAnchor G s₀ c T P) x) _
      (stage_den_gk G s₀ c T P x) (node_den_stage _ zero x) (log_norm_pow G s₀ c T P x) (mass_constant_le G s₀ c T P x))

/-! ### The consumer stage -/

/-- `sourceReady` of the density grid of the stage zero from the source hypotheses (i). -/
theorem stage_ready (G : Grid) (s₀ : Inputs) (M c T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid G s₀ c T P) (le one M) (joinWindow G s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid G s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs G s₀ c T P)) (lift (oneOrder (saturatedGrid G T) (joinBound G c T P))) M)
      (joinWindow G s₀ c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x)) :
    Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x) := by
  have inputs := one_block_inputs (saturatedGrid G T) (joinInputs G s₀ c T P) (joinBound G c T P) M x
    srcF srcG unitAtNodes scalar hv
  exact source_ready_stage (joinGrid G s₀ c T P) zero x inputs.andE₁

/-- **The normalised stage-zero mass of the consumer stage is at most `1`**: the grid
`G = kernelGrid (decayGrid g s₀ c T P) c T P` with the configuration
`s₁ = logInputs (decayGrid g s₀ c T P) s₀ c T P` (the shape read by
`InitialGermJoin.self_germ_join_contradiction`, with `g := decayGrid g s₀ c T P`), its stage-zero
window and `ν = logNorm G s₁ c T P`; the decay guard is discharged. -/
theorem block_mass (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid (decayGrid g s₀ c T P) c T P)
      (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P) (le one M)
      (joinWindow (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid (kernelGrid (decayGrid g s₀ c T P) c T P)
        (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
      (scalarAtCutoff (liftInputs (joinInputs (kernelGrid (decayGrid g s₀ c T P) c T P)
          (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P))
        (lift (oneOrder (saturatedGrid (kernelGrid (decayGrid g s₀ c T P) c T P) T)
          (joinBound (kernelGrid (decayGrid g s₀ c T P) c T P) c T P))) M)
      (joinWindow (kernelGrid (decayGrid g s₀ c T P) c T P) (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*two) (scalarAt T x*scalarAt g.shiftNumerator x)) :
    Γ ⊢[PRAAx] bounded (sum (normJoinWeight (logNorm (kernelGrid (decayGrid g s₀ c T P) c T P)
        (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P) (kernelGrid (decayGrid g s₀ c T P) c T P)
        (logInputs (decayGrid g s₀ c T P) s₀ c T P) c T P)
      (payWindow (decayGrid g s₀ c T P) s₀ c T P x) (pairT zero x)) one one := by
  let G := kernelGrid (decayGrid g s₀ c T P) c T P
  let s₁ := logInputs (decayGrid g s₀ c T P) s₀ c T P
  have hs := stage_ready G s₁ M c T P x srcF srcG unitAtNodes scalar hv
  exact block_mass_window G s₁ c T P _ x hs hw hv margin (decay_guard_paid g s₀ c T P x)

#print axioms mass_node
#print axioms window_mass
#print axioms block_mass_window
#print axioms block_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapMass
