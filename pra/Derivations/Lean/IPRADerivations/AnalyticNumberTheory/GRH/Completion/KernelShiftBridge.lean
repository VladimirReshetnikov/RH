import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelShiftPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapWindow
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The window bridge with the actual window weights against the Mellin power at `s + θ`

Notation of `WindowBridgeSum`: a grid `g` at the datum `x` has the nodes `y_i = a_i/b`
(`a_i = b + o + i`, `b = 2^v`), the window share `windowShare_i = ρ_i · (1/a_i)` (density times the
Jacobian), the barrier, logarithm and centre shares, and for Mellin parameters `p z B` (programs of
the datum) the Mellin power `M_i = point(p, z/B + 1, y_i) ≈ y_i^(z/B) = y_i^(-s)`
(`mellinBody g p z B`). The ACTUAL window weight of the dyadic Laplace quadrature is
`w_i = ρ_i · ((1/a_i) · κ_i)` (`PrimeRemainderDyadicLaplaceQuadrature.weight`), with the kernel
`κ_i = sample_rep(q, a_i, b, J, W) ≈ y_i^(-θ)`, `θ = J/W` (kernel clock `q`, kernel numerator `J`,
kernel denominator `W`).

The shifted Mellin parameter is `shiftedZ g z B = W z - B J` over `shiftedB g B = B W`
(`KernelShiftPower.shiftNumerator`), so `M'_i = point(p, (W z - B J)/(B W) + 1, y_i) ≈
y_i^(-(s+θ))` (`mellinBody g p (shiftedZ g z B) (shiftedB g B)`).

Proved here, as object derivations for free terms:

* `mellin_body_at`, `scalar_shifted_z`, `scalar_shifted_b`: readings of the bodies and programs;
* `share_cap`: `|windowShare_i| ≤ (2 + L + c₊)/b` when `a_i ≤ 2^L b` (`DensityUpperCap.density_cap`);
* `row_shift`: at one node, from `|κ_i| ≤ K`, `|M_i| ≤ K'`, `m ≤ p`, `m ≤ q`, `B, W ≥ 1`,
  `sourceReady` and `a_i ≤ 2^L b`:

      |M_i · w_i - M'_i · windowShare_i| ≤ (2 + L + c₊) · powerError K K' / (b · 2^m)

  (`KernelShiftPower.kernel_mellin_power` times the share cap);
* `window_shifted_bridge`: summed over the window `i < N`, with `window_mellin_bridge` at the
  shifted parameter:

      | Σ_i M_i w_i - ( Σ_i M'_i Bar_i/(bD) + Σ_i M'_i logShare_i
                       - Σ_i nodeBody'_i - Σ_i M'_i c₋/(bF) ) |
        ≤ N (2 + L + c₊) powerError K K' / (b · 2^m),

  i.e. the Mellin-weighted quadrature of the actual window (kernel included) at `s` is the barrier
  plus logarithm/centre quadratures minus the prime Mellin quadrature (`nodeBody` at the shifted
  point) minus the negative-centre quadrature, all at `s + θ`;
* `window_shifted_bridge_capped`: the same with `K = 4`, the kernel cap discharged by the kernel
  guard `cost_i ≤ 2^q` on the window (`KernelCapWindow.window_cap`).

Not proved here (explicit hypotheses of `window_shifted_bridge`): `sourceReady g x`, the near rows
`nearRows g N x` (as in `window_mellin_bridge`), the node range `b + o + N ≤ 2^L b`, `1 ≤ B(x)`,
`1 ≤ W(x)`, the clock comparisons `m ≤ p(x)`, `m ≤ q(x)`, the kernel cap `|κ_i| ≤ K` (or the kernel
guard) and the Mellin cap `|M_i| ≤ K'` on the window (a bound of the sampled power `y_i^(-s)`). The
barrier, logarithm, prime and centre quadratures at `s + θ` are left as finite sums (the centre one
is evaluated in `KernelShiftCentre`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelShiftBridge

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr qadd_sub_cancel)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianScalarExponentialProductTail (termsBounded subst_termsBounded term_bound_at)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel density weight weightBody weight_body_at
  sourceReady nearRows subst_sourceReady)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeNode (windowShare)
open WindowBridgeSum (times times_at windowBody window_body_at barrierBody centreBody mellinBody mellinPower
  window_mellin_bridge)
open JoinNoGoMass (kernelBody kernel_body_at)
open DensityUpperMass (kernelCap nodeRange subst_nodeRange)
open DensityUpperCap (density_cap bounded_rescale)
open KernelShiftPower (powerError shiftNumerator kernel_mellin_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The shifted Mellin parameter as programs of the datum -/

/-- The numerator `W z - B J` of the shifted Mellin point. -/
def shiftedZ (g : Grid) (z B : PTm 1) : PTm 1 := shiftNumerator z B g.kernelNumerator g.kernelDenominator

/-- The denominator `B W` of the shifted Mellin point. -/
def shiftedB (g : Grid) (B : PTm 1) : PTm 1 := B*g.kernelDenominator

theorem scalar_shifted_z (g : Grid) (z B : PTm 1) (x : PTm n) :
    scalarAt (shiftedZ g z B) x =
      shiftNumerator (scalarAt z x) (scalarAt B x) (scalarAt g.kernelNumerator x) (scalarAt g.kernelDenominator x) := by
  simp only [shiftedZ, scalarAt, KernelShiftPower.subst_shiftNumerator]

theorem scalar_shifted_b (g : Grid) (B : PTm 1) (x : PTm n) :
    scalarAt (shiftedB g B) x = scalarAt B x*scalarAt g.kernelDenominator x := by
  simp only [shiftedB, scalarAt, PTm.subst_mul]

theorem mellin_body_at (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    inst2 (mellinBody g p z B) i x = mellinPower g p z B i x := by
  simp [inst2, mellinBody, mellinPower, nodeNum, nodeDen, point, subst_scalarAt]

/-! ### One node -/

/-- **The window share is capped**: `|ρ_i/a_i| ≤ (2 + L + c₊)/b` when `a_i ≤ 2^L b`. -/
theorem share_cap (g : Grid) (i x L : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hr : Γ ⊢[PRAAx] le (nodeNum g i x) (pw two L*nodeDen g x)) :
    Γ ⊢[PRAAx] bounded (windowShare g i x) (two+L+scalarAt g.centerPos x) (nodeDen g x) := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have ha : Γ ⊢[PRAAx] le one (nodeNum g i x) := le_trans hb (le_add_right _ _)
  exact bounded_rescale _ _ _ _ _ (positive_product _ _ hb ha) hb
    (bounded_product _ _ (nodeNum g i x*(two+L+scalarAt g.centerPos x)) (nodeDen g x) one (nodeNum g i x) hb ha
      (density_cap g i x L hs hr) (radius_bounded one _ ha))
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))

theorem regroup (P ρ j κ : PTm n) :
    Γ ⊢[PRAAx] qmul P (qmul ρ (qmul j κ)) ≐ qmul (qmul ρ j) (qmul κ P) := by
  ipra_gauss_eq

/-- **One node**: `|M_i w_i - M'_i windowShare_i| ≤ (2 + L + c₊) powerError K K' / (b 2^m)`. -/
theorem row_shift (g : Grid) (p z B : PTm 1) (i x m L K K' : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hr : Γ ⊢[PRAAx] le (nodeNum g i x) (pw two L*nodeDen g x))
    (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) (hW : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hm : Γ ⊢[PRAAx] le m (scalarAt p x)) (hq : Γ ⊢[PRAAx] le m (scalarAt g.kernelClock x))
    (hκ : Γ ⊢[PRAAx] bounded (kernel g i x) K one)
    (hP : Γ ⊢[PRAAx] bounded (mellinPower g p z B i x) K' one) :
    Γ ⊢[PRAAx] distanceBounded (qmul (mellinPower g p z B i x) (weight g i x))
      (qmul (mellinPower g p (shiftedZ g z B) (shiftedB g B) i x) (windowShare g i x))
      ((two+L+scalarAt g.centerPos x)*powerError K K') (nodeDen g x*unit m) := by
  let a := nodeNum g i x
  let b := nodeDen g x
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha : Γ ⊢[PRAAx] le one a := le_trans hb (le_add_right _ _)
  have kp := kernel_mellin_power (scalarAt g.kernelClock x) (scalarAt p x) m a b (scalarAt g.kernelNumerator x)
    (scalarAt g.kernelDenominator x) (scalarAt z x) (scalarAt B x) K K' ha hb hW hB hq hm hκ hP
  have eP : mellinPower g p (shiftedZ g z B) (shiftedB g B) i x =
      point (scalarAt p x) (shifted (shiftNumerator (scalarAt z x) (scalarAt B x) (scalarAt g.kernelNumerator x)
        (scalarAt g.kernelDenominator x)) (scalarAt B x*scalarAt g.kernelDenominator x))
        (scalarAt B x*scalarAt g.kernelDenominator x) (nodeNum g i x) (nodeDen g x) := by
    simp only [mellinPower, scalar_shifted_z, scalar_shifted_b]
  rw [eP]
  have dm := distance_mul_left hb (unit_positive m) (share_cap g i x L hs hr) kp
  exact distance_congr (regroup _ _ _ _).eqSymm (GaussianRationalPowerAlgebra.qmul_commutative _ _)
    (.eqRefl _) (.eqRefl _) dm

/-! ### The window -/

/-- **The window bridge with the actual weights at `s` against the Mellin power at `s + θ`.** -/
theorem window_shifted_bridge (g : Grid) (p z B : PTm 1) (N x m L K K' : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g N x) (hr : Γ ⊢[PRAAx] nodeRange g N L x)
    (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) (hW : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hm : Γ ⊢[PRAAx] le m (scalarAt p x)) (hq : Γ ⊢[PRAAx] le m (scalarAt g.kernelClock x))
    (kcap : Γ ⊢[PRAAx] kernelCap g N x K) (pcap : Γ ⊢[PRAAx] termsBounded (mellinBody g p z B) N x K' one) :
    Γ ⊢[PRAAx] distanceBounded (sum (times (mellinBody g p z B) (weightBody g)) N x)
      (qsub
        (qadd (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (barrierBody g)) N x)
          (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (WindowBridgeSum.logBody g)) N x))
        (qadd (sum (nodeBody g p (shiftedZ g z B) (shiftedB g B)) N x)
          (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (centreBody g)) N x)))
      (N*((two+L+scalarAt g.centerPos x)*powerError K K')) (nodeDen g x*unit m) := by
  have kcap' : Γ ⊢[PRAAx] termsBounded (kernelBody g) N x K one := kcap
  have rows : Γ ⊢[PRAAx] termsDistance (times (mellinBody g p z B) (weightBody g))
      (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (windowBody g)) N x x
      ((two+L+scalarAt g.centerPos x)*powerError K K') (nodeDen g x*unit m) := by
    unfold termsDistance
    ipra_enter [hi] with [hs, hr, hB, hW, hm, hq, kcap', pcap]
      using [subst_sourceReady, subst_nodeRange, subst_scalarAt, subst_termsBounded]
    have hk : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] bounded (kernel g (var 0) (Syn.shift x)) (Syn.shift K) one := by
      rw [← kernel_body_at]; exact term_bound_at _ _ _ _ _ (var 0) kcap' hi
    have hP : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] bounded (mellinPower g p z B (var 0) (Syn.shift x)) (Syn.shift K') one := by
      rw [← mellin_body_at]; exact term_bound_at _ _ _ _ _ (var 0) pcap hi
    have hnode : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (nodeNum g (var 0) (Syn.shift x)) (pw two (Syn.shift L)*nodeDen g (Syn.shift x)) :=
      le_trans (add_le_add_left _ (add_le_add_left _ (le_of_lt hi))) hr
    rw [times_at, times_at, weight_body_at, window_body_at, mellin_body_at, mellin_body_at]
    simpa [Syn.shift, powerError, nodeDen, subst_scalarAt, GaussianCoefficientNameBounds.subst_unit] using
      row_shift g p z B (var 0) (Syn.shift x) (Syn.shift m) (Syn.shift L) (Syn.shift K) (Syn.shift K')
        hs hnode hB hW hm hq hk hP
  let Z' := shiftedZ g z B
  let B' := shiftedB g B
  let M' := mellinBody g p Z' B'
  have hD : Γ ⊢[PRAAx] le one (nodeDen g x*unit m) := positive_product _ _ (unit_positive _) (unit_positive _)
  have total := sum_distance _ _ N x x _ _ hD rows
  let SW := sum (times M' (windowBody g)) N x
  let SP := sum (nodeBody g p Z' B') N x
  let SC := sum (times M' (centreBody g)) N x
  let SB := sum (times M' (barrierBody g)) N x
  let SL := sum (times M' (WindowBridgeSum.logBody g)) N x
  have bridge : Γ ⊢[PRAAx] qadd (qadd SW SP) SC ≐ qadd SB SL := window_mellin_bridge g p Z' B' N x hs hn
  have solve : Γ ⊢[PRAAx] qsub (qadd SB SL) (qadd SP SC) ≐ SW :=
    (qsub_congr (((GaussianRationalSumAlgebra.qadd_associative SW SP SC).eqSymm.eqTrans bridge).eqSymm.eqTrans
      (GaussianReciprocalHorner.qadd_commutative SW (qadd SP SC))) (.eqRefl _)).eqTrans
      (qadd_sub_cancel (qadd SP SC) SW (sum_canonical _ _ _))
  exact distance_congr (.eqRefl _) solve.eqSymm (.eqRefl _) (.eqRefl _) total

/-- **The capped form**: `K = 4` from the kernel guard `cost_i ≤ 2^q` on the window. -/
theorem window_shifted_bridge_capped (g : Grid) (p z B : PTm 1) (N x m L K' : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g N x) (hr : Γ ⊢[PRAAx] nodeRange g N L x)
    (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) (hW : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hm : Γ ⊢[PRAAx] le m (scalarAt p x)) (hq : Γ ⊢[PRAAx] le m (scalarAt g.kernelClock x))
    (guard : Γ ⊢[PRAAx] KernelCapWindow.kernelGuard g N x)
    (pcap : Γ ⊢[PRAAx] termsBounded (mellinBody g p z B) N x K' one) :
    Γ ⊢[PRAAx] distanceBounded (sum (times (mellinBody g p z B) (weightBody g)) N x)
      (qsub
        (qadd (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (barrierBody g)) N x)
          (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (WindowBridgeSum.logBody g)) N x))
        (qadd (sum (nodeBody g p (shiftedZ g z B) (shiftedB g B)) N x)
          (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (centreBody g)) N x)))
      (N*((two+L+scalarAt g.centerPos x)*powerError (two*two) K')) (nodeDen g x*unit m) :=
  window_shifted_bridge g p z B N x m L (two*two) K' hs hn hr hB hW hm hq
    (KernelCapWindow.window_cap g N x hW guard) pcap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelShiftBridge
