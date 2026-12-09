import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelFloorRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapWindow

/-!
# An absolute lower bound for the kernel samples on a window

Notation of `KernelCapSample` and `KernelCapWindow`: the representative kernel sample
`κ = |s|²`, `s` the plain sample of the half exponent `J/(2W)` at the clock `p' ≥ q`, the target
`t = (b/a)^J` and the cost `powerCost(a, b, J, 2W)`.

If the node lies in `[b, 2^L b]` then `t ≥ 2^(-L J)`, and if the error `cost/2^(p')` is at most
`t/4` then `|s^(2W)| ≥ 2^(-(L J + 1))`; a root bound with `L J + 2 ≤ 2 W m` gives `|s| ≥ 2^(-m)`,
so `κ ≥ 2^(-2m)`.

Proved here, as object derivations for free terms:

* `target_lower`: `|(b/a)^J| ≥ 2^(-L J)` when `a ≤ 2^L b`;
* `half_sample_floor`: `|s| ≥ 2^(-m)` under `L J + 2 ≤ m (2W)` and the **floor guard**
  `4 · 2^(L J) · cost ≤ 2^q`;
* `sample_floor`: `κ ≥ 2^(-m) · 2^(-m)`;
* `node_floor`: the same for the kernel of a grid at a node `i < M` of a window with the node range
  `b + o + M ≤ 2^L b` (`DensityUpperMass.nodeRange`);
* `window_floor`: **the kernel floor** `kernelFloor g M x (2^(m+m))` (`κ_i ≥ 2^(-(m+m))` for every
  `i < M`, the hypothesis `kfloor` of `JoinNoGoMass.split_mass` and `JoinNoGoGerms`) from `W ≥ 1`,
  the node range, `L J + 2 ≤ m (2W)` and the floor guard on the window (`floorGuard`).

Not proved here: the floor guard, the node range, `W ≥ 1` and the arithmetic choice of `m` are
explicit hypotheses. The floor guard needs a kernel clock `q ≥ L J + 2 + log₂ cost`, i.e. one that
grows with the log range `L` of the window; it is not paid here (on the joined grid it can be paid
like `KernelCapPaid` pays the cap guard, with `2^(L J + 2) · cost_i` in place of `cost_i`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelFloorWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalReciprocal (power power_canonical)
open GaussianRationalLowerBounds (lower lower_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel)
open PrimeRemainderPositiveLaplaceRationalExponential (target powerCost sample_power_error)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open JoinNoGoOrder (lower_radius lowerTerms subst_lowerTerms)
open JoinNoGoMass (kernelBody kernel_body_at kernelFloor)
open DensityUpperMass (nodeRange subst_nodeRange)
open KernelCapSample (halfClock halfSample rep_square half_clock_le)
open KernelCapWindow (nodeCost subst_nodeCost)
open KernelFloorRoot (norm_square_lower near_lower root_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### One sample -/

/-- `|(b/a)^J| ≥ 2^(-L J)` when `1 ≤ a ≤ 2^L b`. -/
theorem target_lower (a b J L : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hr : Γ ⊢[PRAAx] le a (pw two L*b)) :
    Γ ⊢[PRAAx] lower (target a b J) one (pw two (L*J)) :=
  lower_radius (pw b J) (pw a J) one (pw two (L*J)) (pw_one_le ha J) (pw_one_le Common.one_le_two _)
    (le_congr (one_mul _).eqSymm ((pw_mul_bases _ _ J).eqTrans (congrMul (pw_pow two L J) (.eqRefl _)))
      (pw_le_pw J hr))

/-- **The plain sample of the half exponent is at least `2^(-m)`** under the floor guard. -/
theorem half_sample_floor (q a b J W L m : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hW : Γ ⊢[PRAAx] le one W) (hr : Γ ⊢[PRAAx] le a (pw two L*b))
    (hm : Γ ⊢[PRAAx] le (L*J+two) (m*(two*W)))
    (guard : Γ ⊢[PRAAx] le (two*two*pw two (L*J)*powerCost a b J (two*W)) (unit q)) :
    Γ ⊢[PRAAx] lower (halfSample q a b J W) one (pw two m) := by
  let p := halfClock q a b J W
  let T := pw two (L*J)
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le Common.one_le_two _
  have hw2 : Γ ⊢[PRAAx] le one (two*W) := by ipra_le 2*sl hW+1
  have err := sample_power_error p a b J (two*W) ha hb hw2
  have ht : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (target a b J) :=
    GaussianRationalHorner.ofGaussian_canonical _ _ (pw_one_le ha J)
  have hε : Γ ⊢[PRAAx] le (two*two*T*powerCost a b J (two*W)) (unit p) :=
    le_trans guard (GaussianExponentialReference.unit_monotone (half_clock_le q a b J W))
  have near := near_lower _ _ _ _ T ht (unit_positive p) hT (target_lower a b J L ha hr) err hε
  have e22 : Γ ⊢[PRAAx] pw two two ≐ two*two := (pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl two))
  have e : Γ ⊢[PRAAx] pw two (L*J+two) ≐ two*(two*T) :=
    (pw_add two (L*J) two).eqTrans ((congrMul (.eqRefl T) e22).eqTrans (by ipra_ring))
  have hQ : Γ ⊢[PRAAx] le (two*(two*T)) (pw (pw two m) (two*W)) :=
    le_congr e (pw_pow two m (two*W)).eqSymm (pw_le_pw_exp Common.one_le_two hm)
  exact root_floor _ _ _ _ (pw_one_le Common.one_le_two m) (Common.one_le_mul _ _ Common.one_le_two hT) near hQ

/-- **The representative kernel sample is at least `2^(-m) · 2^(-m)`** under the floor guard. -/
theorem sample_floor (q a b J W L m : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hW : Γ ⊢[PRAAx] le one W) (hr : Γ ⊢[PRAAx] le a (pw two L*b))
    (hm : Γ ⊢[PRAAx] le (L*J+two) (m*(two*W)))
    (guard : Γ ⊢[PRAAx] le (two*two*pw two (L*J)*powerCost a b J (two*W)) (unit q)) :
    Γ ⊢[PRAAx] lower (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W) one
      (pw two m*pw two m) :=
  lower_congr (rep_square q a b J W).eqSymm (.eqRefl _) (.eqRefl _)
    (norm_square_lower _ _ (pw_one_le Common.one_le_two m) (half_sample_floor q a b J W L m ha hb hW hr hm guard))

/-! ### A window of a grid -/

/-- **The floor guard** on the window `M` with the log range `L`: `4 · 2^(L J) · cost_i ≤ 2^q` for
every `i < M`. -/
def floorGuard (g : Grid) (M L x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    le (two*two*pw two (Syn.shift L*scalarAt g.kernelNumerator (Syn.shift x))*nodeCost g (var 0) (Syn.shift x))
      (unit (scalarAt g.kernelClock (Syn.shift x))))

/-- **One node**: `κ_i ≥ 2^(-m) · 2^(-m)`. -/
theorem node_floor (g : Grid) (i M L m x : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x)) (hr : Γ ⊢[PRAAx] nodeRange g M L x)
    (hm : Γ ⊢[PRAAx] le (L*scalarAt g.kernelNumerator x+two) (m*(two*scalarAt g.kernelDenominator x)))
    (guard : Γ ⊢[PRAAx] le (two*two*pw two (L*scalarAt g.kernelNumerator x)*nodeCost g i x)
      (unit (scalarAt g.kernelClock x))) :
    Γ ⊢[PRAAx] lower (kernel g i x) one (pw two m*pw two m) := by
  have hai : Γ ⊢[PRAAx] le (nodeNum g i x) (pw two L*nodeDen g x) :=
    le_trans (add_le_add_left (nodeDen g x) (add_le_add_left (scalarAt g.offset x) (le_of_lt hi))) hr
  exact sample_floor (scalarAt g.kernelClock x) (nodeNum g i x) (nodeDen g x) (scalarAt g.kernelNumerator x)
    (scalarAt g.kernelDenominator x) L m (le_trans (unit_positive _) (le_add_right _ _)) (unit_positive _)
    hw hai hm guard

/-- **The kernel floor on the window**: `κ_i ≥ 2^(-(m+m))` for every `i < M`. -/
theorem window_floor (g : Grid) (M L m x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x)) (hr : Γ ⊢[PRAAx] nodeRange g M L x)
    (hm : Γ ⊢[PRAAx] le (L*scalarAt g.kernelNumerator x+two) (m*(two*scalarAt g.kernelDenominator x)))
    (guard : Γ ⊢[PRAAx] floorGuard g M L x) :
    Γ ⊢[PRAAx] kernelFloor g M x (pw two (m+m)) := by
  show Γ ⊢[PRAAx] lowerTerms (kernelBody g) M x one (pw two (m+m))
  unfold lowerTerms
  ipra_enter [hi] with [hw, hr, hm] using [subst_nodeRange, subst_scalarAt]
  have hk := guard.allOpen.wk.impE hi
  have h := node_floor g (var 0) (Syn.shift M) (Syn.shift L) (Syn.shift m) (Syn.shift x) hi hw hr hm hk
  rw [kernel_body_at]
  simpa [Syn.shift] using lower_congr (.eqRefl _) (.eqRefl _) (pw_add two (Syn.shift m) (Syn.shift m)).eqSymm h

#print axioms target_lower
#print axioms half_sample_floor
#print axioms sample_floor
#print axioms node_floor
#print axioms window_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelFloorWindow
