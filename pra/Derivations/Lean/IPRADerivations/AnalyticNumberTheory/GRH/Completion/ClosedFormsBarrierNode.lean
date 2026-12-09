import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsPowerNames
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsBarrierSum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceBarrierAgreement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The barrier times the Mellin power at one node, against the power at the shifted exponent

At a node `a/b` (`1 ≤ b ≤ a`), with the barrier `Bar = barrier(a, b, j, w, 2^u)` of exponent
`θ = j/w`, `w = k + 1`, the Mellin power `μ_p = point(p, z/B + 1, a, b) ≈ (a/b)^{z/B}` read at the
clock `p`, and a target exponent `z'/B'` with `z'/B' − 1 = z/B − j/w` (`hcoef`), the target power
`point(t, z', B', a, b) ≈ (a/b)^{z/B − θ}` read at the clock `t`:

* `node_value`: for every precision `r` with `r ≤ p`, `r ≤ t`, the barrier clock late enough,
  `barrierClock(k, r) ≤ u` (`PrimeRemainderPositiveLaplaceBarrierAgreement`), and a cap `K` on the
  universal bound of the Mellin power name at the node (`U(powerF, μ-data) ≤ K`):

      |μ_p · Bar/2^u − 2·point(t, z', B', a, b)| ≤ (10 + K)/2^r;

* `node_share`: the same with the Jacobian `1/b` on both sides: `|μ_p · Bar/(b·2^u) −
  2·panel(t, z', B', a, b)| ≤ (10 + K)/(b·2^r)`, i.e. the node comparison of
  `ClosedFormsBarrierSum.barrierNodes` at one node.

The proof: `Bar/2^u` is within `1/2^r` of twice the exponential representative of
`exp((j/w)L(b/a))` at an internal clock `q` (`observations_agree`); the representative times the
Mellin power is the power name at `(z', B')` (`ClosedFormsPowerNames.mellin_barrier_product`); the
remaining errors are clock changes of regular names (`point_at`, `cross_at`), the sample error of
the named product (`multiply_sample_error`) and `Bar ≤ 2·2^u` (`barrier_bounds`).

Not proved here: nothing beyond the displayed hypotheses. The cap `K` is a hypothesis (the
universal bound `GaussianNameBounds.U` of the Mellin power name at the node is a computed program;
no closed-form estimate of it in `a/b` is derived).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsBarrierNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianEulerIntegrandName (coefficient powerF)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono
  distance_two_errors)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qnegative distanceBounded bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open PrimeRemainderMellinPowerCell (panel)
open PrimeRemainderPositiveLaplaceBarrier (barrier barrier_bounds)
open PrimeRemainderPositiveLaplaceBarrierAgreement (barrierClock exponentialClock observations_agree)
open ClosedFormsBarrierSum (twoPoint)
open ClosedFormsPowerNames (RepF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The data of the Mellin power name `(a/b)^{z/B}`. -/
def mellinData (z B a b : PTm n) : PTm n := GaussianEulerIntegrandName.powerData (shifted z B) B a b

/-- The data of the barrier's exponential representative. -/
def repData (a b j w : PTm n) : PTm n := PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b j w

/-- The modulus of the named product of the Mellin power and the representative. -/
def productModulus (z B a b j w : PTm n) : PTm n := multiplyModulus powerF RepF (mellinData z B a b) (repData a b j w)

/-- The internal clock of the comparison at precision `r`. -/
def nodeClock (z B a b j k r : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (productModulus z B a b j (succ k)+one) r+exponentialClock a b j k r

/-- The error numerator `10 + K` (as a sum of the five contributions). -/
def valueBudget (K : PTm n) : PTm n := ((two*two+K*one)+two*one)+two*two

ipra_subst valueBudget

theorem two_bound : Γ ⊢[PRAAx] bounded (twoPoint : PTm n) two one := radius_bounded two one (le_refl one)

/-- **One node, without the Jacobian.** -/
theorem node_value (p z B z' B' t a b j k u r K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hcoef : Γ ⊢[PRAAx] coefficient z' B' ≐
      qadd (coefficient (shifted z B) B) (qnegative (radiusPoint j (succ k))))
    (hu : Γ ⊢[PRAAx] le (barrierClock k r) u) (hrp : Γ ⊢[PRAAx] le r p) (hrt : Γ ⊢[PRAAx] le r t)
    (hK : Γ ⊢[PRAAx] le (GaussianNameBounds.U powerF (mellinData z B a b)) K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (point p (shifted z B) B a b) (radiusPoint (barrier a b j (succ k) (unit u)) (unit u)))
      (qmul twoPoint (point t z' B' a b)) (valueBudget K) (unit r) := by
  let w := succ k
  let μd := mellinData z B a b
  let ρd := repData a b j w
  let q := nodeClock z B a b j k r
  let β := radiusPoint (barrier a b j w (unit u)) (unit u)
  let μq := ap2 powerF q μd
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b := .andI (le_trans hb hab) hb
  have hr := unit_positive (Γ := Γ) r
  have hμ : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN powerF μd :=
    ClosedFormsPowerNames.power_regular (coefficient (shifted z B) B) a b hs
  have hrq : Γ ⊢[PRAAx] le r q := le_trans (le_add_right r _) (le_add_right _ _)
  -- the barrier is at most two
  have hβ : Γ ⊢[PRAAx] bounded β two one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (unit_positive u) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (barrier_bounds a b j w (unit u) hab).andE₁)
      (radius_bounded _ _ (unit_positive u))
  -- E1: the Mellin power from the clock `p` to the clock `q`
  have e1 : Γ ⊢[PRAAx] distanceBounded (qmul β (ap2 powerF p μd)) (qmul β μq) (two*two) (unit r) :=
    distance_mul_left_one hr hβ
      (distance_two_errors _ _ _ _ _ (unit_positive p) (unit_positive q) hr
        (GaussianExponentialReference.unit_monotone hrp) (GaussianExponentialReference.unit_monotone hrq)
        (GaussianNameEquivalence.point_at powerF μd p q hμ))
  -- E2: the barrier against twice the representative at the clock `q`
  have e2 : Γ ⊢[PRAAx] distanceBounded (qmul β μq) (qmul twoPoint (qmul μq (ap2 RepF q ρd))) (K*one) (unit r) :=
    distance_congr (qmul_commutative _ _)
      (by ipra_gauss_eq using [PrimeRemainderPositiveLaplaceExponentialRepresentative.sample, repData])
      (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hr
        (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one)
          (mul_le_mul_right one hK) (GaussianNameBounds.sample_bound powerF μd q hμ))
        (observations_agree a b j k r u q hab hb hu (le_add_left _ _)))
  -- E4: the product of the samples against the named product
  have e4 : Γ ⊢[PRAAx] distanceBounded (qmul twoPoint (qmul μq (ap2 RepF q ρd)))
      (qmul twoPoint (ap2 (multiplyF powerF RepF) q (multiplyData powerF RepF μd ρd))) (two*one) (unit r) :=
    distance_mul_left_one hr two_bound
      (distance_radius_mono _ _ _ _ one (unit r) (unit_positive q) hr
        (le_congr (.eqRefl _) (one_mul (unit q)).eqSymm
          (le_trans (GaussianFastValueCut.query_budget (productModulus z B a b j w+one) r)
            (GaussianExponentialReference.unit_monotone
              (le_add_right (GaussianFastValueCut.exponent (productModulus z B a b j w+one) r) (exponentialClock a b j k r)))))
        (distance_symmetric _ _ _ _ (unit_positive q)
          (GaussianNameRingLaws.multiply_sample_error powerF RepF μd ρd q hμ
            (ClosedFormsPowerNames.representative_regular a b j w hs))))
  -- E5: the named product against the power at `(z', B')`
  have e5 : Γ ⊢[PRAAx] distanceBounded
      (qmul twoPoint (ap2 (multiplyF powerF RepF) q (multiplyData powerF RepF μd ρd)))
      (qmul twoPoint (point t z' B' a b)) (two*two) (unit r) :=
    distance_mul_left_one hr two_bound
      (distance_two_errors _ _ _ _ _ (unit_positive q) (unit_positive t) hr
        (GaussianExponentialReference.unit_monotone hrq) (GaussianExponentialReference.unit_monotone hrt)
        (GaussianNameEquivalence.cross_at _ _ _ _ q t
          (ClosedFormsPowerNames.mellin_barrier_product z B z' B' a b j w hs (Common.one_le_succ k) hcoef)))
  exact distance_congr (qmul_commutative _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hr
      (distance_triangle_same _ _ _ _ _ _ hr (distance_triangle_same _ _ _ _ _ _ hr e1 e2) e4) e5)

/-- **One node, with the Jacobian `1/b`**: the node comparison of `ClosedFormsBarrierSum`. -/
theorem node_share (p z B z' B' t a b j k u r K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hcoef : Γ ⊢[PRAAx] coefficient z' B' ≐
      qadd (coefficient (shifted z B) B) (qnegative (radiusPoint j (succ k))))
    (hu : Γ ⊢[PRAAx] le (barrierClock k r) u) (hrp : Γ ⊢[PRAAx] le r p) (hrt : Γ ⊢[PRAAx] le r t)
    (hK : Γ ⊢[PRAAx] le (GaussianNameBounds.U powerF (mellinData z B a b)) K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (point p (shifted z B) B a b) (radiusPoint (barrier a b j (succ k) (unit u)) (b*unit u)))
      (qmul twoPoint (panel t z' B' a b)) (one*valueBudget K) (b*unit r) :=
  distance_congr (by ipra_gauss_eq with [hb, unit_positive u] using [radiusPoint, radiusNumerator])
    (by ipra_gauss_eq using [panel]) (.eqRefl _) (.eqRefl _)
    (distance_mul_left hb (unit_positive r) (radius_bounded one b hb)
      (node_value p z B z' B' t a b j k u r K hb hab hcoef hu hrp hrt hK))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsBarrierNode
