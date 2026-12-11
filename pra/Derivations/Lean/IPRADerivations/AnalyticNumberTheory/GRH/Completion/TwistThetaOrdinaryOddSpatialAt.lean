import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialFunding

/-! The funded spatial comparison on the literal compact-interval
period height, with one prescribed rational error denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialAt

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierOddPeriodizationTail (clockCost subst_clockCost)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryOddSpatialFold (residueSum subst_residueSum)
open TwistThetaOrdinaryOddSpatialFunding (head requiredClock spatial_funded)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare)
open TwistThetaOriginalTruncation (thetaSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A later literal period height uses the fixed spatial theta prefix.
The auxiliary π observation may use the same clock as the root snapshot. -/
theorem spatial_at (p h P M U V t K D x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (width : Γ ⊢[PRAAx] le U V) (inverse : Γ ⊢[PRAAx] le V (num 16*(P*U)))
    (height : Γ ⊢[PRAAx] le (head P M one (num 16) t) K)
    (root : Γ ⊢[PRAAx] le (requiredClock P M U one (num 16) t x) h)
    (value : Γ ⊢[PRAAx] le (requiredClock P M U one (num 16) t x) p)
    (hour : Γ ⊢[PRAAx] le (clockCost (numeratorSquare h P U) K) (unit p))
    (hD : Γ ⊢[PRAAx] le one D) (pay : Γ ⊢[PRAAx] le (num 4*D) (unit t)) :
    let K₀ := head P M one (num 16) t
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let y := thetaSum plainBody (P*K₀) P U V one p zero x
    Γ ⊢[PRAAx] distanceBounded (qmul (fraction (P*U) V) (residueSum p c d P K)) (qadd y y) one D := by
  intro K₀ c d y
  let L := monus K K₀
  have split : Γ ⊢[PRAAx] K ≐ K₀+L := eq_add_of_le height
  have timeRead : Γ ⊢[PRAAx] clockCost c K ≐ clockCost c (K₀+L) := by
    ipra_congr (clockCost (var 0) (var 1) : PTm 2) with [.eqRefl c, split] using [subst_clockCost]
  have resRead : Γ ⊢[PRAAx] residueSum p c d P K ≐ residueSum p c d P (K₀+L) := by
    ipra_congr (residueSum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl c, .eqRefl d, .eqRefl P, split] using [subst_residueSum]
  have same := spatial_funded p h h P M U V one (num 16) t L x hp odd class7 hU hV
    (le_congr (.eqRefl _) (one_mul V).eqSymm width) inverse root root value
    (le_congr timeRead (.eqRefl _) hour)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive t) hD
    (le_congr (.eqRefl _) (one_mul (unit t)).eqSymm pay)
    (distance_congr (qmul_congr (.eqRefl _) resRead).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) same)

#print axioms spatial_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialAt
