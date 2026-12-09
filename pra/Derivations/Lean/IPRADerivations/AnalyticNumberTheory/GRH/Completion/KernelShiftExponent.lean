import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogAntisymmetry
import IPRADerivations.Analysis.Euler.Integration.GaussianEulerIntegrandName
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The exponent of the kernel plus the exponent of the Mellin power is one named exponent

Notation: for naturals `a, b ≥ 1` (the node `y = a/b`), `ℓ = log(a/b)` and `ℓ' = log(b/a)` are the
named positive rational logarithms (`GaussianPositiveRationalLogarithm.logF` at `data a b`,
`data b a`), and `f = multiplyF constantF logF` is the named product of a constant with a logarithm.

* The kernel of the dyadic Laplace window at the node is a sample of the named exponential of
  `x₁ = (J/W) · ℓ'` (`PrimeRemainderPositiveLaplaceRationalExponential.exponentData a b J W`), i.e.
  of `(b/a)^(J/W) = y^(-θ)`, `θ = J/W`.
* The Mellin power `point p z B a b` is the sample of the named exponential of
  `y_z = (z/B - 1) · ℓ` (`GaussianEulerIntegrandName.powerExponentData z B a b`), i.e. of
  `y^(z/B - 1)`.

Proved here, as object derivations for free terms:

* `bound_cross`: two regular names whose samples at the same clock `m` are within `K/2^m` for every
  `m` are cross-equivalent (`|f_s - g_t| ≤ 2^-s + 2^-t`); the constant `K` is removed by the
  original slack removal (`GaussianRationalSlackRemoval.slack_removal`), generalising
  `GaussianNameEquivalence.diagonal_to_cross` from `K = 2`;
* `constant_bound`: every Gaussian rational `q` satisfies `|q| ≤ constantCap q` (the ceiling of its
  constant name);
* `exponent_close`: for `c' + J/W = c` (`c = coefficient z B`, `c' = coefficient Z D`, Gaussian
  rationals), `|r| ≤ K_r`, `|c'| ≤ K_c`, the sample at the clock `m` of the named sum `x₁ + y_z` is
  within `(14 K_r + 2 K_c)/2^m` of the sample of `y_Z = c' · ℓ`. The samples are
  `r λ'₁ + c λ₂` and `c' λ₃` with `λ'₁` a sample of `ℓ'` and `λ₂, λ₃` samples of `ℓ` at clocks
  `≥ m`; their difference is `r (λ₂ + λ'₁) + c' (λ₂ - λ₃)`, bounded by the sampled antisymmetry
  of the logarithm (`WindowLogAntisymmetry.log_antisymmetry`, `|λ₂ + λ'₁| ≤ 14/2^m`) and the
  regularity of `ℓ` (`|λ₂ - λ₃| ≤ 2/2^m`);
* `exponent_cross`: hence `x₁ + y_z ~ y_Z` as names (cross-equivalence), with no hypothesis beyond
  `a, b, B, D ≥ 1` and the exact identity `c' + J/W = c`.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelShiftExponent

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (addF addData)
open GaussianNameEquivalence (crossEquivalent point_at)
open GaussianRationalHorner (qzero qadd qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianExponentialReference (add_sample unit_monotone)
open GaussianEulerIntegrandName (coefficient powerExponentData powerClock power_exponent_at)
open GaussianPositiveRationalLogarithm (logF sample)
open PrimeRemainderPositiveLaplaceRationalExponential (exponentF exponentData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Cross-equivalence from a diagonal bound with an arbitrary constant -/

/-- `|f_m(x) - g_m(y)| ≤ K/2^m` for every clock `m`. -/
def diagonalBound (f g : PR 2) (x y K : PTm n) : Fm PTm n := .all
  (distanceBounded (ap2 f (var 0) (Syn.shift x)) (ap2 g (var 0) (Syn.shift y)) (Syn.shift K) (unit (var 0)))

ipra_subst diagonalBound [Syn.subst_shift, Syn.shift_subst]

theorem diagonal_bound_at (f g : PR 2) (x y K m : PTm n) (h : Γ ⊢[PRAAx] diagonalBound f g x y K) :
    Γ ⊢[PRAAx] distanceBounded (ap2 f m x) (ap2 g m y) K (unit m) := by
  simpa [diagonalBound] using h.allE m

theorem bound_slack (f g : PR 2) (x y K s t m : PTm n)
    (hF : Γ ⊢[PRAAx] pointCN f x) (hG : Γ ⊢[PRAAx] pointCN g y)
    (hd : Γ ⊢[PRAAx] diagonalBound f g x y K) : Γ ⊢[PRAAx]
    GaussianRationalSlackRemoval.slack (qsub (ap2 f s x) (ap2 g t y))
      (unit s+unit t) (unit s*unit t) (K+two) m :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_through_diagonal s t m K
      (point_at f x s m hF) (diagonal_bound_at f g x y K m hd) (point_at g y m t hG))

theorem bound_cross_at (f g : PR 2) (x y K s t : PTm n)
    (hF : Γ ⊢[PRAAx] pointCN f x) (hG : Γ ⊢[PRAAx] pointCN g y)
    (hd : Γ ⊢[PRAAx] diagonalBound f g x y K) : Γ ⊢[PRAAx]
    distanceBounded (ap2 f s x) (ap2 g t y) (unit s+unit t) (unit s*unit t) := by
  apply GaussianRationalSlackRemoval.slack_removal _ _ _ (K+two)
    (positive_product _ _ (unit_positive s) (unit_positive t))
  ipra_enter with [hf := hF, hg := hG, he := hd]
    using [GaussianEuclideanDistanceName.subst_pointCN, subst_diagonalBound, two, one]
  exact bound_slack f g _ _ _ _ _ (var 0) hf hg he

/-- **Diagonal closeness with any constant gives cross-equivalence** of regular names. -/
theorem bound_cross (f g : PR 2) (x y K : PTm n)
    (hF : Γ ⊢[PRAAx] pointCN f x) (hG : Γ ⊢[PRAAx] pointCN g y)
    (hd : Γ ⊢[PRAAx] diagonalBound f g x y K) : Γ ⊢[PRAAx] crossEquivalent f g x y := by
  ipra_enter with [hf := hF, hg := hG, he := hd]
    using [GaussianEuclideanDistanceName.subst_pointCN, subst_diagonalBound]
  exact bound_cross_at f g _ _ _ (var 1) (var 0) hf hg he

/-! ### A bound for every Gaussian rational -/

/-- The ceiling of the constant name of `q`. -/
def constantCap (q : PTm n) : PTm n := GaussianNameBounds.U constantF q

theorem constant_bound (q : PTm n) : Γ ⊢[PRAAx] bounded q (constantCap q) one :=
  bound_congr (constant_at zero q) (.eqRefl _) (.eqRefl _)
    (GaussianNameBounds.sample_bound constantF q zero (constant_regular q))

/-! ### The exponents add -/

/-- The cleared difference of the two exponent samples. -/
theorem shift_identity (r c' l₁ l₂ l₃ : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qmul r l₁) (qmul (qadd c' r) l₂)) (qmul c' l₃) ≐
      qadd (qmul r (qsub l₂ (qsub qzero l₁))) (qmul c' (qsub l₂ l₃)) := by
  ipra_gauss_eq

/-- **The exponent samples agree at every clock**: for `c' + J/W = c`, `|J/W| ≤ K_r`, `|c'| ≤ K_c`,
`|(x₁ + y_z)_m - (y_Z)_m| ≤ (14 K_r + 2 K_c)/2^m`. -/
theorem exponent_close (a b J W z B Z D Kr Kc m : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] qadd (coefficient Z D) (radiusPoint J W) ≐ coefficient z B)
    (hr : Γ ⊢[PRAAx] bounded (radiusPoint J W) Kr one) (hc' : Γ ⊢[PRAAx] bounded (coefficient Z D) Kc one) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 (addF exponentF exponentF) m (addData (exponentData a b J W) (powerExponentData z B a b)))
      (ap2 exponentF m (powerExponentData Z D a b)) (Kr*num 14+Kc*two) (unit m) := by
  let e := GaussianFastValueCut.exponent two m
  let r := radiusPoint J W
  let c' := coefficient Z D
  let t₁ := WindowLogProduct.logClock a b r e
  let t₂ := powerClock e z B a b
  let t₃ := powerClock m Z D a b
  let l₁ := sample t₁ b a
  let l₂ := sample t₂ a b
  let l₃ := sample t₃ a b
  let M := unit m
  have hM : Γ ⊢[PRAAx] le one M := unit_positive m
  have me : Γ ⊢[PRAAx] le m e := le_add_right _ _
  have m1 : Γ ⊢[PRAAx] le M (unit t₁) := unit_monotone (le_trans me (le_add_right _ _))
  have m2 : Γ ⊢[PRAAx] le M (unit t₂) := unit_monotone (le_trans me (le_add_right _ _))
  have m3 : Γ ⊢[PRAAx] le M (unit t₃) := unit_monotone (le_add_right _ _)
  have left : Γ ⊢[PRAAx]
      ap2 (addF exponentF exponentF) m (addData (exponentData a b J W) (powerExponentData z B a b)) ≐
        qadd (qmul r l₁) (qmul (qadd c' r) l₂) :=
    (add_sample exponentF exponentF _ _ m).eqTrans (qadd_congr (WindowLogProduct.query_at a b r e)
      ((power_exponent_at e z B a b).eqTrans (qmul_congr hc.eqSymm (.eqRefl _))))
  have right : Γ ⊢[PRAAx] ap2 exponentF m (powerExponentData Z D a b) ≐ qmul c' l₃ :=
    power_exponent_at m Z D a b
  have anti := WindowLogAntisymmetry.log_antisymmetry a b t₂ t₁ ha hb
  have d1 : Γ ⊢[PRAAx] bounded (qsub l₂ (qsub qzero l₁)) (num 14) M :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive t₂) (unit_positive t₁)) hM
      (by ipra_le 7*𝔞 (unit t₂)*sl m1+7*𝔞 (unit t₁)*sl m2) anti
  have reg := point_at logF (GaussianPositiveRationalLogarithm.data a b) t₂ t₃
    (GaussianPositiveRationalLogarithm.name_regular a b (.andI ha hb))
  have d2 : Γ ⊢[PRAAx] bounded (qsub l₂ l₃) two M :=
    GaussianRationalDistanceOrder.distance_two_errors _ _ _ _ _ (unit_positive t₂) (unit_positive t₃) hM m2 m3 reg
  have b1 : Γ ⊢[PRAAx] bounded (qmul r (qsub l₂ (qsub qzero l₁))) (Kr*num 14) M :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul M)
      (bounded_product r _ Kr one (num 14) M (le_refl one) hM hr d1)
  have b2 : Γ ⊢[PRAAx] bounded (qmul c' (qsub l₂ l₃)) (Kc*two) M :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul M)
      (bounded_product c' _ Kc one two M (le_refl one) hM hc' d2)
  have total := GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ M hM b1 b2
  exact bound_congr ((qsub_congr left right).eqTrans (shift_identity r c' l₁ l₂ l₃)).eqSymm
    (.eqRefl _) (.eqRefl _) total

/-- **The exponent of the kernel plus the exponent of the Mellin power is the shifted exponent**:
`x₁ + y_z ~ y_Z` as names, for `c' + J/W = c`. -/
theorem exponent_cross (a b J W z B Z D : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] qadd (coefficient Z D) (radiusPoint J W) ≐ coefficient z B) :
    Γ ⊢[PRAAx] crossEquivalent (addF exponentF exponentF) exponentF
      (addData (exponentData a b J W) (powerExponentData z B a b)) (powerExponentData Z D a b) := by
  have hr := constant_bound (Γ := Γ) (radiusPoint J W)
  have hc' := constant_bound (Γ := Γ) (coefficient Z D)
  refine bound_cross _ _ _ _ (constantCap (radiusPoint J W)*num 14+constantCap (coefficient Z D)*two)
    (GaussianNameArithmetic.add_fast _ _ _ _
      (PrimeRemainderPositiveLaplaceRationalExponential.exponent_regular a b J W ha hb)
      (GaussianEulerIntegrandName.power_exponent_regular z B a b (.andI hB (.andI ha hb))))
    (GaussianEulerIntegrandName.power_exponent_regular Z D a b (.andI hD (.andI ha hb))) ?_
  ipra_enter with [ha, hb, hc, hr, hc']
    using [GaussianRationalHorner.subst_qadd, GaussianEulerIntegrandName.subst_coefficient,
      GaussianDominantPairAlgebra.subst_radiusPoint, GaussianRationalMetric.subst_bounded,
      GaussianNameArithmetic.subst_addData, PrimeRemainderPositiveLaplaceRationalExponential.subst_exponentData,
      GaussianEulerIntegrandName.subst_powerExponentData, GaussianRationalMetric.subst_distanceBounded]
  exact exponent_close _ _ _ _ _ _ _ _ _ _ (var 0) ha hb hc hr hc'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelShiftExponent
