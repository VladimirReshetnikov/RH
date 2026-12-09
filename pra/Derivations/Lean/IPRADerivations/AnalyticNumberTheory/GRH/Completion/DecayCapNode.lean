import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayCapSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpWeights

/-!
# One normalised weight of the anchored stage zero under the decaying kernel bound

Notation of `DensityUpperJoin` and `DecayCapWindow`: the joined grid `G₀ = joinGrid G s₀ c T P`
with grid clock `v`, the anchor exponent `r`, the density grid `gd = stageGrid G₀` with denominator
`b = 2^v` and the kernel grid `gk = joinStage G s₀ c T P` with denominator `b' = 2^(v+r)`, both at
the datum `y = (0, x)`; under the anchor room the two grids have the same nodes
`a_i = b' + o' + i ≥ b' + i` (`stage_node_eq`).

## The node

The **dyadic index** of the node is `L_i = dyadicIndex(a_i, v + r)`: `a_i ≤ 2^(L_i) b' ≤ 2a_i`
(`DecayCapSum.dyadic_index_bounds`), so `a_i ≤ 2^(L_i + r) b` and the density cap of
`DensityUpperCap` holds at the node with the log range `L_i + r` (not the log range of a window):

  `|w̃_i| = |ρ_i (1/a_i) κ_i 2^(-ν)| ≤ (2 + L_i + r + c₊) · κ_i / (b 2^ν)`,

and with the decay `κ_i ≤ (2 b'^m)²/(a_i^m)²` (`DecayCapWindow.stage_node_decay`, `m = m₁ + 1`):

  `|w̃_i| ≤ (2 + L_i + r + c₊) · (2 b'^m)² / (b (a_i^m)² 2^ν)`          (`stage_weight_decay`).

## The inverse-square envelope

With `Y = 2 + r + c₊`, a factor `G ≤ (2^(L_i))^e` (an exponential of the node's log range; `G = 1`
for the mass) and `e + 1 ≤ 2m₁`, the arithmetic `node_core`

  `(Y + L) G b'^(2m₁) (b'+i)² ≤ Y 2^(2m₁) a^(2m₁) a²`     (from `Y + L ≤ Y 2^L`,
  `G 2^L ≤ (2^L)^(2m₁)`, `(2^L b')^(2m₁) ≤ (2a)^(2m₁)`, `b' + i ≤ a`)

turns the node bound into the envelope `4 Y 2^(2m₁) b'² / ((b'+i)² b 2^ν)` of
`DecayCapSum.square_sum`, uniformly in the node: the logarithmic growth of the density constant
and of `G` is paid by the extra decay `2m₁ ≥ e + 1`.

Proved here, as object derivations for free terms:

* `node_core`: the arithmetic above;
* `weight_decay`: `|ρ_i (1/a_i) κ_i| ≤ (2 + L + c₊) K/(b K')` for any grids under `sourceReady`,
  `a_i ≤ 2^L b` and `|κ_i| ≤ K/K'`;
* `stage_den_gk`, `stage_node_eq`, `stage_node_range`, `stage_density_range`: the anchored stage
  zero (denominators, equal nodes under the anchor room, the dyadic index, the density range);
* `stage_weight_decay`: the normalised weight bound above, from `sourceReady` of `gd`, `w, v ≥ 1`,
  the margin `2m ≤ T u` and the decay guard at the node.

Not proved here: `sourceReady`, `w ≥ 1`, `v ≥ 1`, the margin and the decay guard at the node are
explicit hypotheses of `stage_weight_decay` (the guard is paid by `DecayCapWindow.decay_guard_paid`,
`sourceReady` follows from the source hypotheses of the consumer).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel sourceReady)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid at_stage)
open BlockCoverStage (node_den_stage)
open AnchoredChainGrid (anchorGrid anchor_den_at anchor_node_num splitWeight split_weight_body_at)
open KernelExpWeights (stage_node_num node_num_congr)
open NormalisedJoinStep (scale_body_at scaled_body_at)
open NormalisedJoinPole (normJoinWeight)
open OneBlockJoin (joinGrid joinAnchor joinStage)
open DensityUpperCap (density_cap bounded_rescale)
open DecayCapSum (dyadicIndex dyadic_index_bounds)
open DecayCapWindow (decayCost decayRoom stage_node_decay)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Arithmetic -/

/-- `Y + L ≤ Y 2^L` for `Y ≥ 1`. -/
theorem log_absorb (Y L : PTm n) (hY : Γ ⊢[PRAAx] le one Y) : Γ ⊢[PRAAx] le (Y+L) (Y*pw two L) := by
  have hP : Γ ⊢[PRAAx] le (succ L) (pw two L) := RationalClosure.succ_le_two_pow L
  ipra_le 𝔞 Y*sl hP+sl hY*𝔞 L

/-- `pw x (two*k) = pw x k · pw x k`. -/
theorem pw_double (x k : PTm n) : Γ ⊢[PRAAx] pw x (two*k) ≐ pw x k*pw x k :=
  (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two*k ≐ k+k) (.eqRefl x)).eqTrans (pw_add x k k)

/-- The combination of the four node inequalities. -/
theorem core_combine (Y L G P PK Q TK Am a s : PTm n) (h1 : Γ ⊢[PRAAx] le (Y+L) (Y*P))
    (h2 : Γ ⊢[PRAAx] le (G*P) PK) (h3 : Γ ⊢[PRAAx] le (PK*(Q*Q)) (TK*(Am*Am)))
    (h4 : Γ ⊢[PRAAx] le s a) :
    Γ ⊢[PRAAx] le ((Y+L)*G*(Q*Q)*(s*s)) (Y*TK*(Am*Am)*(a*a)) := by
  ipra_le sl h1*𝔞 G*𝔞 Q*𝔞 Q*𝔞 s*𝔞 s+𝔞 Y*sl h2*𝔞 Q*𝔞 Q*𝔞 s*𝔞 s+𝔞 Y*sl h3*𝔞 s*𝔞 s+
    𝔞 Y*𝔞 TK*𝔞 Am*𝔞 Am*sl h4*(𝔞 a+𝔞 s)

/-- **The node arithmetic**: `(Y + L) G b'^(2m₁) s² ≤ Y 2^(2m₁) a^(2m₁) a²` from `Y ≥ 1`,
`G ≤ (2^L)^e`, `e + 1 ≤ 2m₁`, `2^L b' ≤ 2a` and `s ≤ a`. -/
theorem node_core (Y L G e m₁ b a s : PTm n) (hY : Γ ⊢[PRAAx] le one Y)
    (hG : Γ ⊢[PRAAx] le G (pw (pw two L) e)) (he : Γ ⊢[PRAAx] le (succ e) (two*m₁))
    (hL : Γ ⊢[PRAAx] le (pw two L*b) (two*a)) (hs : Γ ⊢[PRAAx] le s a) :
    Γ ⊢[PRAAx] le ((Y+L)*G*(pw b m₁*pw b m₁)*(s*s)) (Y*pw two (two*m₁)*(pw a m₁*pw a m₁)*(a*a)) := by
  let P := pw two L
  let k := two*m₁
  have hP1 : Γ ⊢[PRAAx] le one P := pw_one_le Common.one_le_two L
  have h2 : Γ ⊢[PRAAx] le (G*P) (pw P k) :=
    le_trans (mul_le_mul_right P hG) (le_congr (pw_succ P e) (.eqRefl _) (pw_le_pw_exp hP1 he))
  have h3 : Γ ⊢[PRAAx] le (pw P k*(pw b m₁*pw b m₁)) (pw two k*(pw a m₁*pw a m₁)) := by
    have e1 : Γ ⊢[PRAAx] pw P k*pw b k ≐ pw (P*b) k := (pw_mul_bases P b k).eqSymm
    have e2 : Γ ⊢[PRAAx] pw (two*a) k ≐ pw two k*pw a k := pw_mul_bases two a k
    exact le_congr (e1.eqSymm.eqTrans (congrMul (.eqRefl _) (pw_double b m₁)))
      (e2.eqTrans (congrMul (.eqRefl _) (pw_double a m₁))) (pw_le_pw k hL)
  exact core_combine Y L G P (pw P k) (pw b m₁) (pw two k) (pw a m₁) a s (log_absorb Y L hY) h2 h3 hs

/-! ### One split weight with a rational kernel bound -/

/-- **One split weight**: `|ρ_i (1/a_i) κ_i| ≤ (2 + L + c₊) K/(b K')` from `sourceReady`,
`a_i ≤ 2^L b` and `|κ_i| ≤ K/K'`. -/
theorem weight_decay (gd gk : Grid) (i y L K K' : PTm n) (hs : Γ ⊢[PRAAx] sourceReady gd y)
    (hL : Γ ⊢[PRAAx] le (nodeNum gd i y) (pw two L*nodeDen gd y)) (hK' : Γ ⊢[PRAAx] le one K')
    (hk : Γ ⊢[PRAAx] bounded (kernel gk i y) K K') :
    Γ ⊢[PRAAx] bounded (splitWeight gd gk i y) ((two+L+scalarAt gd.centerPos y)*K) (nodeDen gd y*K') := by
  let a := nodeNum gd i y
  let b := nodeDen gd y
  let C := two+L+scalarAt gd.centerPos y
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha1 : Γ ⊢[PRAAx] le one a := le_trans hb (le_add_right _ _)
  have hρ := density_cap gd i y L hs hL
  have hJ : Γ ⊢[PRAAx] bounded (radiusPoint one a) one a := radius_bounded one a ha1
  have hJκ := bounded_product _ _ one a K K' ha1 hK' hJ hk
  have haK : Γ ⊢[PRAAx] le one (a*K') := Common.one_le_mul _ _ ha1 hK'
  have hw := bounded_product _ _ (a*C) b (one*K) (a*K') hb haK hρ hJκ
  have e : Γ ⊢[PRAAx] (a*C*(one*K))*(b*K') ≐ (C*K)*(b*(a*K')) := by ipra_ring
  exact bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ hb haK) (Common.one_le_mul _ _ hb hK') hw
    (le_congr (.eqRefl _) e (le_refl _))

/-! ### The anchored stage zero -/

/-- The kernel denominator `b' = 2^(v+r)` of the anchored stage zero. -/
theorem stage_den_gk (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] nodeDen (joinStage G s₀ c T P) (pairT zero x) ≐
      pw two (scalarAt (joinGrid G s₀ c T P).gridClock x+scalarAt (joinAnchor G s₀ c T P) x) := by
  have h := node_den_stage (Γ := Γ) (anchorGrid (joinGrid G s₀ c T P) (joinAnchor G s₀ c T P)) zero x
  rw [anchor_den_at] at h
  exact h

/-- The kernel grid and the density grid of the anchored stage zero have the same nodes. -/
theorem stage_node_eq (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] nodeNum (joinStage G s₀ c T P) i (pairT zero x) ≐
      nodeNum (stageGrid (joinGrid G s₀ c T P)) i (pairT zero x) := by
  have room := OneBlockJoinClock.clock_anchor_room (Γ := Γ) (ContinuationAssembly.saturatedGrid G T) s₀
    (OneBlockJoin.joinBound G c T P) x
  have e1 := anchor_node_num (Γ := Γ) (joinGrid G s₀ c T P) (joinAnchor G s₀ c T P) i x room.andE₁
  rw [stage_node_num, stage_node_num]
  exact (node_num_congr _ i (snd_pair zero x)).eqTrans
    (e1.eqTrans (node_num_congr _ i (snd_pair zero x)).eqSymm)

/-- The dyadic index of the node `i` of the anchored stage zero. -/
abbrev nodeIndex (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) : PTm n :=
  dyadicIndex (nodeNum (joinStage G s₀ c T P) i (pairT zero x)) (scalarAt (joinStage G s₀ c T P).gridClock (pairT zero x))

/-- `a_i ≤ 2^(L_i) b' ≤ 2 a_i`. -/
theorem stage_node_range (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (nodeNum (joinStage G s₀ c T P) i (pairT zero x))
        (pw two (nodeIndex G s₀ c T P i x)*nodeDen (joinStage G s₀ c T P) (pairT zero x)) ⋏
      le (pw two (nodeIndex G s₀ c T P i x)*nodeDen (joinStage G s₀ c T P) (pairT zero x))
        (two*nodeNum (joinStage G s₀ c T P) i (pairT zero x)) :=
  dyadic_index_bounds _ _ (le_add_right _ _)

/-- **The density range of the node**: `a_i ≤ 2^(L_i + r) b`. -/
theorem stage_density_range (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (nodeNum (stageGrid (joinGrid G s₀ c T P)) i (pairT zero x))
      (pw two (nodeIndex G s₀ c T P i x+scalarAt (joinAnchor G s₀ c T P) x)*
        nodeDen (stageGrid (joinGrid G s₀ c T P)) (pairT zero x)) := by
  let L := nodeIndex G s₀ c T P i x
  let v := scalarAt (joinGrid G s₀ c T P).gridClock x
  let r := scalarAt (joinAnchor G s₀ c T P) x
  have h1 := (stage_node_range (Γ := Γ) G s₀ c T P i x).andE₁
  have eb' := stage_den_gk (Γ := Γ) G s₀ c T P x
  have eb : Γ ⊢[PRAAx] nodeDen (stageGrid (joinGrid G s₀ c T P)) (pairT zero x) ≐ pw two v :=
    node_den_stage _ zero x
  have e : Γ ⊢[PRAAx] pw two L*pw two (v+r) ≐ pw two (L+r)*pw two v :=
    (congrMul (.eqRefl _) (pw_add two v r)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] pw two L*(pw two v*pw two r) ≐ (pw two L*pw two r)*pw two v).eqTrans
        (congrMul (pw_add two L r).eqSymm (.eqRefl _)))
  exact le_congr (stage_node_eq G s₀ c T P i x)
    ((congrMul (.eqRefl _) eb').eqTrans (e.eqTrans (congrMul (.eqRefl _) eb.eqSymm))) h1

/-- **One normalised weight of the anchored stage zero under the decay**: with `m = m₁ + 1`,
`|w̃_i| ≤ (2 + (L_i + r) + c₊)(2 b'^m)²/(b (a_i^m)² 2^ν)`. -/
theorem stage_weight_decay (ν : PTm 1) (G : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x m : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid (joinGrid G s₀ c T P)) (pairT zero x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt G.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*m) (scalarAt T x*scalarAt G.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] le (decayCost (joinStage G s₀ c T P) i (pairT zero x))
      (decayRoom (joinStage G s₀ c T P) (pairT zero x))) :
    Γ ⊢[PRAAx] bounded (inst2 (normJoinWeight ν G s₀ c T P) i (pairT zero x))
      (((two+(nodeIndex G s₀ c T P i x+scalarAt (joinAnchor G s₀ c T P) x)+
          scalarAt (stageGrid (joinGrid G s₀ c T P)).centerPos (pairT zero x))*
        ((two*pw (nodeDen (joinStage G s₀ c T P) (pairT zero x)) m)*
          (two*pw (nodeDen (joinStage G s₀ c T P) (pairT zero x)) m)))*one)
      ((nodeDen (stageGrid (joinGrid G s₀ c T P)) (pairT zero x)*
          (pw (nodeNum (joinStage G s₀ c T P) i (pairT zero x)) m*pw (nodeNum (joinStage G s₀ c T P) i (pairT zero x)) m))*
        pw two (scalarAt ν (sndT (pairT zero x)))) := by
  let gd := stageGrid (joinGrid G s₀ c T P)
  let gk := joinStage G s₀ c T P
  let y := pairT zero x
  have hk := stage_node_decay G s₀ c T P i x m hw hv margin guard
  have ha : Γ ⊢[PRAAx] le one (nodeNum gk i y) := le_trans (unit_positive _) (le_add_right _ _)
  have hK' : Γ ⊢[PRAAx] le one (pw (nodeNum gk i y) m*pw (nodeNum gk i y) m) :=
    Common.one_le_mul _ _ (pw_one_le ha m) (pw_one_le ha m)
  have hwgt := weight_decay gd gk i y _ _ _ hs (stage_density_range G s₀ c T P i x) hK' hk
  show Γ ⊢[PRAAx] bounded (inst2 (NormalisedJoinStep.scaledBody ν
    (AnchoredChainGrid.splitWeightBody gd gk)) i y) _ _
  rw [scaled_body_at, split_weight_body_at, scale_body_at]
  have h2 : Γ ⊢[PRAAx] le one (pw two (scalarAt ν (sndT y))) := pw_one_le Common.one_le_two _
  exact bounded_product _ _ _ _ one _ (Common.one_le_mul _ _ (unit_positive _) hK') h2 hwgt (radius_bounded one _ h2)

#print axioms node_core
#print axioms weight_decay
#print axioms stage_node_eq
#print axioms stage_density_range
#print axioms stage_weight_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapNode
