import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelShiftExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapSample
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerSum

/-!
# The window kernel times the Mellin power is the Mellin power at the shifted exponent

Notation: at a node `y = a/b` (`a, b ≥ 1`) the kernel of the dyadic Laplace window is the
representative sample `κ = sample_rep(q, a, b, J, W)` at the kernel clock `q`, a sample of a name of
`(b/a)^θ = y^(-θ)`, `θ = J/W` (`W ≥ 1`); the Mellin power is `P = point(p, z, B, a, b)`, the sample
at the clock `p` of the named power `y^(z/B - 1)` (`B ≥ 1`). In the window bridge
(`WindowBridgeSum.mellinPower`) the Mellin power is `point(p, z/B + 1, y) ≈ y^(z/B) = y^(-s)`.

Proved here, as object derivations for free terms:

* `kernel_power`: for a second power `P' = point(p', Z, D, a, b)` with the exact exponent identity
  `(Z/D - 1) + J/W = z/B - 1` (Gaussian rationals), the clocks `m ≤ q`, `m ≤ p`, `m ≤ p'` and the
  magnitude bounds `|κ| ≤ K`, `|P| ≤ K'`:

      |κ · P - P'| ≤ (2(2 + K') + 2K + 2)/2^m        (`powerError K K'`).

  The chain of names is `κ ~ exp((J/W) log(b/a))` (`original_exponential`), the product of the two
  exponentials at a common radius (`GaussianExponentialRadiusIndependence.same_input_cross`) is the
  exponential of the named sum (`GaussianExponentialAddition.exponential_add_cross`), and the named
  sum is the shifted exponent (`KernelShiftExponent.exponent_cross`), whose exponential is `P'`
  (`independent_radii_proper`). The product of the samples is the sample of the product name at
  the kernel clock (`multiply_at`), each factor within `2/2^m` of its own sample.
* `kernel_power_capped`: the same with `K = 4` from the kernel-clock guard
  `powerCost(a, b, J, 2W) ≤ 2^q` and `b ≤ a` (`KernelCapSample.sample_cap`).
* `shiftNumerator z B J W = W z - B J` over `B W`: `shift_point`
  (`(W z - B J)/(B W) + J/W = z/B`) and `shift_coefficient` (the identity of `kernel_power` for the
  Mellin parameters `shifted z B` over `B` and `shifted (W z - B J) (B W)` over `B W`).
* `kernel_mellin_power`: **the Mellin form**: with `P = point(p, z/B + 1, y) ≈ y^(z/B) = y^(-s)`
  and `P' = point(p, (W z - B J)/(B W) + 1, y) ≈ y^(z/B - θ) = y^(-(s+θ))`,
  `|κ · P - P'| ≤ powerError K K' / 2^m` for `m ≤ q`, `m ≤ p`, `|κ| ≤ K`, `|P| ≤ K'`.

Not proved here: the bound `|P| ≤ K'` of the Mellin power sample is an explicit hypothesis (it is a
bound of the sampled power `y^(-s)`, not of the kernel); `|κ| ≤ K` is an explicit hypothesis of
`kernel_power` (discharged by the kernel-clock guard in `kernel_power_capped`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelShiftPower

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianEulerIntegrandName (coefficient powerExponentData)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameArithmetic (addF addData multiplyModulus)
open GaussianNameEquivalence (crossEquivalent cross_at cross_trans)
open GaussianRadiusExponentialName (nameF data)
open GaussianExponentialRadiusIndependence (input_widen same_input_cross independent_radii_proper)
open GaussianExponentialReference (add_input recode_fixed unit_monotone)
open GaussianRationalHorner (qadd qmul ofGaussian qmul_canonical ofGaussian_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qone)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same
  distance_two_errors)
open PrimeRemainderPositiveLaplaceRationalExponential (exponentF exponentData powerCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The numerator of the error of `kernel_power`. -/
def powerError (K K' : PTm n) : PTm n := two*(two+K')+K*two+two

/-- **The kernel times the Mellin power is the shifted Mellin power.** -/
theorem kernel_power (q p p' m a b J W z B Z D K K' : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one W)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] le m q) (hp : Γ ⊢[PRAAx] le m p) (hp' : Γ ⊢[PRAAx] le m p')
    (hc : Γ ⊢[PRAAx] qadd (coefficient Z D) (radiusPoint J W) ≐ coefficient z B)
    (hκ : Γ ⊢[PRAAx] bounded (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W) K one)
    (hP : Γ ⊢[PRAAx] bounded (point p z B a b) K' one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W) (point p z B a b))
      (point p' Z D a b) (powerError K K') (unit m) := by
  let f := exponentF
  let x₁ := exponentData a b J W
  let y := powerExponentData z B a b
  let y' := powerExponentData Z D a b
  let R := GaussianNameBounds.U f x₁+GaussianNameBounds.U f y
  let k := GaussianFastValueCut.exponent (multiplyModulus (nameF f) (nameF f) (data R x₁) (data R y)) q
  let A := ap2 (nameF f) k (data R x₁)
  let Zs := ap2 (nameF f) k (data R y)
  let κ := PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W
  let P := point p z B a b
  let P' := point p' Z D a b
  let M := unit m
  have hM : Γ ⊢[PRAAx] le one M := unit_positive m
  have hx₁ : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x₁ :=
    PrimeRemainderPositiveLaplaceRationalExponential.exponent_regular a b J W ha hb
  have hy : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f y :=
    GaussianEulerIntegrandName.power_exponent_regular z B a b (.andI hB (.andI ha hb))
  have hy' : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f y' :=
    GaussianEulerIntegrandName.power_exponent_regular Z D a b (.andI hD (.andI ha hb))
  have i₁ := exponential_input f x₁ hx₁
  have iy := exponential_input f y hy
  have iy' := exponential_input f y' hy'
  have iR₁ : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input f R x₁ := input_widen f _ R x₁ i₁ (le_add_right _ _)
  have iRy : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input f R y :=
    input_widen f _ R y iy (le_congr (.eqRefl _) (add_comm _ _) (le_add_right _ _))
  have hR : Γ ⊢[PRAAx] le one R := le_trans (GaussianNameBounds.U_positive f x₁) (le_add_right _ _)
  have mk : Γ ⊢[PRAAx] le M (unit k) := unit_monotone (le_trans hq (le_add_right _ _))
  -- the kernel against the exponential of `x₁` at the common radius
  have c1 := cross_trans _ _ _ _ _ _
    (PrimeRemainderPositiveLaplaceExponentialRepresentative.original_exponential a b J W ha hb hW)
    (same_input_cross f _ R x₁ i₁ iR₁)
  have dκ : Γ ⊢[PRAAx] distanceBounded κ A two M :=
    distance_two_errors _ _ _ _ _ (unit_positive q) (unit_positive k) hM (unit_monotone hq) mk
      (cross_at _ _ _ _ q k c1)
  -- the Mellin power against the exponential of `y` at the common radius
  have dP : Γ ⊢[PRAAx] distanceBounded P Zs two M :=
    distance_two_errors _ _ _ _ _ (unit_positive p) (unit_positive k) hM (unit_monotone hp) mk
      (cross_at _ _ _ _ p k (same_input_cross f _ R y iy iRy))
  have dZ1 : Γ ⊢[PRAAx] distanceBounded Zs P two one :=
    distance_radius_mono _ _ _ _ _ _ hM (le_refl one) (by ipra_le 2*sl hM) (distance_symmetric _ _ _ _ hM dP)
  have hZ : Γ ⊢[PRAAx] bounded Zs (two+K') one :=
    bound_congr (.eqRefl _) (by ipra_ring) (one_mul one)
      (GaussianReconstructionRoots.norm_from_distance Zs P two one K' one (le_refl one) (le_refl one) dZ1 hP)
  -- the product of the samples
  have pd : Γ ⊢[PRAAx] distanceBounded (qmul A Zs) (qmul κ P) (two*(two+K')+K*two) M :=
    GaussianNameArithmetic.product_distance A κ Zs P two two M (two+K') K hM
      (distance_symmetric _ _ _ _ hM dκ) (distance_symmetric _ _ _ _ hM dP) hZ hκ
  -- the product name is the exponential of the shifted exponent
  have c3 : Γ ⊢[PRAAx] crossEquivalent (GaussianExponentialAddition.productF f f) (nameF f)
      (GaussianExponentialAddition.productData f f R x₁ y) (data (GaussianNameBounds.U f y') y') :=
    cross_trans _ _ _ _ _ _ (GaussianExponentialAddition.exponential_add_cross f f R x₁ y hR iR₁ iRy)
      (independent_radii_proper (addF f f) f (R+R) _ (addData x₁ y) y' (add_input f f R x₁ y iR₁ iRy) iy'
        (KernelShiftExponent.exponent_cross a b J W z B Z D ha hb hB hD hc))
  have d3 : Γ ⊢[PRAAx] distanceBounded
      (ap2 (GaussianExponentialAddition.productF f f) q (GaussianExponentialAddition.productData f f R x₁ y)) P' two M :=
    distance_two_errors _ _ _ _ _ (unit_positive q) (unit_positive p') hM (unit_monotone hq) (unit_monotone hp')
      (cross_at _ _ _ _ q p' c3)
  have e3 : Γ ⊢[PRAAx]
      ap2 (GaussianExponentialAddition.productF f f) q (GaussianExponentialAddition.productData f f R x₁ y) ≐
        qmul A Zs :=
    (GaussianNameArithmetic.multiply_at (nameF f) (nameF f) (data R x₁) (data R y) q).eqTrans
      (recode_fixed _ (qmul_canonical _ _))
  exact distance_triangle_same _ _ _ _ _ _ hM (distance_symmetric _ _ _ _ hM pd)
    (distance_congr e3 (.eqRefl _) (.eqRefl _) (.eqRefl _) d3)

/-- **The capped form**: `|κ · P - P'| ≤ powerError 4 K' / 2^m` under the kernel-clock guard. -/
theorem kernel_power_capped (q p p' m a b J W z B Z D K' : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hba : Γ ⊢[PRAAx] le b a)
    (hW : Γ ⊢[PRAAx] le one W) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] le m q) (hp : Γ ⊢[PRAAx] le m p) (hp' : Γ ⊢[PRAAx] le m p')
    (hc : Γ ⊢[PRAAx] qadd (coefficient Z D) (radiusPoint J W) ≐ coefficient z B)
    (guard : Γ ⊢[PRAAx] le (powerCost a b J (two*W)) (unit q))
    (hP : Γ ⊢[PRAAx] bounded (point p z B a b) K' one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W) (point p z B a b))
      (point p' Z D a b) (powerError (two*two) K') (unit m) :=
  kernel_power q p p' m a b J W z B Z D (two*two) K' ha hb hW hB hD hq hp hp' hc
    (KernelCapSample.sample_cap q a b J W ha hb hba hW guard) hP

/-! ### The shifted Mellin parameter -/

/-- The numerator `W z - B J` of `z/B - J/W` over `B W`. -/
def shiftNumerator (z B J W : PTm n) : PTm n :=
  GaussianRootAlgebra.sub (scale W z) (scale B (radiusNumerator J))

ipra_subst shiftNumerator

/-- `(W z - B J)/(B W) + J/W = z/B`. -/
theorem shift_point (z B J W : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] qadd (ofGaussian (shiftNumerator z B J W) (B*W)) (radiusPoint J W) ≐ ofGaussian z B := by
  ipra_gauss_eq with [hB, hW] using [shiftNumerator, GaussianRootAlgebra.sub, radiusPoint, radiusNumerator]

/-- The power exponent of `shifted z B` over `B` is `z/B`. -/
theorem shifted_exponent (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (shifted z B) B ≐ ofGaussian z B :=
  (GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient z B hB).eqTrans
    ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
      (GaussianRationalLinearProduct.add_sub_right qone (ofGaussian z B) (ofGaussian_canonical _ _ hB)))

/-- The exponent identity of `kernel_power` for the shifted Mellin parameter. -/
theorem shift_coefficient (z B J W : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] qadd (coefficient (shifted (shiftNumerator z B J W) (B*W)) (B*W)) (radiusPoint J W) ≐
      coefficient (shifted z B) B :=
  (qadd_congr (shifted_exponent _ _ (positive_product _ _ hB hW)) (.eqRefl _)).eqTrans
    ((shift_point z B J W hB hW).eqTrans (shifted_exponent z B hB).eqSymm)

/-- **The Mellin form**: `κ · y^(-s)` against `y^(-(s+θ))` at one clock `p` of the Mellin power. -/
theorem kernel_mellin_power (q p m a b J W z B K K' : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one W)
    (hB : Γ ⊢[PRAAx] le one B) (hq : Γ ⊢[PRAAx] le m q) (hp : Γ ⊢[PRAAx] le m p)
    (hκ : Γ ⊢[PRAAx] bounded (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W) K one)
    (hP : Γ ⊢[PRAAx] bounded (point p (shifted z B) B a b) K' one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W) (point p (shifted z B) B a b))
      (point p (shifted (shiftNumerator z B J W) (B*W)) (B*W) a b) (powerError K K') (unit m) :=
  kernel_power q p p m a b J W (shifted z B) B _ (B*W) K K' ha hb hW hB (positive_product _ _ hB hW) hq hp hp
    (shift_coefficient z B J W hB hW) hκ hP

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelShiftPower
