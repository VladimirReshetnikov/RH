import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialNamed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianNormalizationPayment

/-! Choose a fixed spatial lattice head before selecting the frozen
Gaussian and its independently later observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialFunding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierOddPeriodizationTail (clockCost)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaGaussianNormalizationPayment (spatialCost spatial_paid)
open TwistThetaGaussianUniformCoefficientBudget (coefficient_units_positive)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryOddSpatialFold (residueSum)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare spatial_bilateral)
open TwistThetaOrdinaryOddSpatialTail (scaled_residue_tail)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator root_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- The head depends on the desired tolerance, a requested minimum,
and physical bounds for the two time ratios. -/
def head (P M T L t : PTm n) : PTm n :=
  succ (M+((P*T)*(P*(num 48*pw L (num 4))))*unit t)

theorem head_positive (P M T L t : PTm n) : Γ ⊢[PRAAx] le one (head P M T L t) := Common.one_le_succ _

theorem head_extends (P M T L t : PTm n) : Γ ⊢[PRAAx] le M (head P M T L t) :=
  le_trans (le_add_right _ _) (le_succ_self _)

def weight (P K T t : PTm n) : PTm n := (two*((P*K)*((P*K)*T)))*unit t

/-- A single independently prescribed floor pays each of the three
clocks in the retained spatial coefficient comparison. -/
def observationFloor (P K U T t x : PTm n) : PTm n :=
  exponent (weight P K T t*spatialCost (U*(P*K)) x) zero

def requiredClock (P M U T L t x : PTm n) : PTm n :=
  observationFloor P (head P M T L t) U T t x

theorem coefficient_guards (h P U V : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le one (numeratorSquare h P U) ⋏ le one (denominatorSquare h V) := by
  let a := numerator h (P*U)
  let b := denominator h V
  have hb := unit_positive (Γ := Γ) (GaussianGammaHalfSqrtPi.rootClock h)
  have ha : Γ ⊢[PRAAx] le one (rootNumerator h) := le_trans hb (root_range h).andE₁
  have hA : Γ ⊢[PRAAx] le one a := positive_product _ _ ha (positive_product _ _ hP hU)
  have hB : Γ ⊢[PRAAx] le one b := positive_product _ _ hb hV
  exact .andI (positive_product _ _ hA hA) (positive_product _ _ hB hB)

/-- The fourth power of the physical reciprocal time controls the
tail ratio uniformly over the chosen square-root π observation. -/
theorem tail_ratio (h P U V L : PTm n) (inverse : Γ ⊢[PRAAx] le V (L*(P*U))) :
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    Γ ⊢[PRAAx] le (d*d) (pw L (num 4)*(c*c)) := by
  intro c d
  let a := numerator h (P*U)
  let b := denominator h V
  have first := mul_le_mul_left (rootDenominator h) inverse
  have second := mul_le_mul_right (L*(P*U)) (root_range (Γ := Γ) h).andE₁
  have bound : Γ ⊢[PRAAx] le b (L*a) :=
    le_congr (.eqRefl _) (by unfold a numerator; ipra_ring) (le_trans first second)
  have square := Common.mul_le_mul bound bound
  have fourth := Common.mul_le_mul square square
  have pow : Γ ⊢[PRAAx] pw L (num 4) ≐ (L*L)*(L*L) := by ipra_pow_eq
  have move : Γ ⊢[PRAAx] ((L*a)*(L*a))*((L*a)*(L*a)) ≐ ((L*L)*(L*L))*(c*c) := by
    change Γ ⊢[PRAAx] ((L*a)*(L*a))*((L*a)*(L*a)) ≐ ((L*L)*(L*L))*((a*a)*(a*a))
    ipra_ring
  exact le_congr (.eqRefl _) (move.eqTrans (congrMul pow.eqSymm (.eqRefl _))) fourth

/-- The computed fixed head and the supplied later clocks give the
original doubled theta prefix to four dyadic units. -/
theorem spatial_funded (p h q P M U V T L t J x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (width : Γ ⊢[PRAAx] le U (T*V)) (inverse : Γ ⊢[PRAAx] le V (L*(P*U)))
    (root : Γ ⊢[PRAAx] le (requiredClock P M U T L t x) h)
    (pi : Γ ⊢[PRAAx] le (requiredClock P M U T L t x) q)
    (value : Γ ⊢[PRAAx] le (requiredClock P M U T L t x) p)
    (hour : Γ ⊢[PRAAx] le (clockCost (numeratorSquare h P U) (head P M T L t+J)) (unit p)) :
    let K := head P M T L t
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let y := thetaSum plainBody (P*K) P U V one p zero x
    Γ ⊢[PRAAx] distanceBounded (qmul (fraction (P*U) V) (residueSum p c d P (K+J))) (qadd y y) (num 4) (unit t) := by
  intro K c d y
  let W := weight P K T t
  let A := U*(P*K)
  let u := requiredClock P M U T L t x
  have hP := Common.one_le_of_pos (Common.pos_of_two_le hp.andE₁)
  have hK := head_positive (Γ := Γ) P M T L t
  have guards := coefficient_guards (Γ := Γ) h P U V hP hU hV
  have rootFunds : Γ ⊢[PRAAx] le (W*spatialCost A x) (unit u) := by
    exact le_congr ((congrMul (.eqRefl _) (pw_zero two)).eqTrans (Common.mul_one_right _))
      (.eqRefl _) (query_budget (W*spatialCost A x) zero)
  have rootLate : Γ ⊢[PRAAx] le h (GaussianGammaHalfSqrtPi.rootClock h) :=
    le_trans (le_succ_self h) (le_succ_self (succ h))
  have hFunds := le_trans rootFunds (dyadic_monotone _ _ (le_trans root rootLate))
  have qFunds := le_trans rootFunds (dyadic_monotone _ _ pi)
  have pFunds := le_trans rootFunds (dyadic_monotone _ _ value)
  have namedFunds := spatial_paid p h q A x W hFunds qFunds pFunds
  have hD := coefficient_units_positive (Γ := Γ) p h q
  have hVt := unit_positive (Γ := Γ) t
  have first := scaled_residue_tail p c d P K J U V T hP guards.andE₁ guards.andE₂ hK hV width hour
  have second := spatial_bilateral p h q P K U V T x hp odd class7 hV width
  have bound := tail_ratio (Γ := Γ) h P U V L inverse
  have size : Γ ⊢[PRAAx] le (((P*T)*(P*(num 48*pw L (num 4))))*unit t) K :=
    le_trans (le_add_left _ M) (le_succ_self _)
  have tailFunds : Γ ⊢[PRAAx] le (((P*T)*(P*(num 48*(d*d))))*unit t) (one*((c*c)*K)) := by
    have x := natEq (Γ := Γ) (one_mul ((c*c)*K))
    change Γ ⊢[PRAAx] le (d*d) (pw L (num 4)*(c*c)) at bound
    ipra_le 48*(𝔞 P)^2*𝔞 T*𝔞 (unit t)*sl bound+(𝔞 c)^2*sl size using linear_combination x
  have left := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (positive_product _ _ guards.andE₁ guards.andE₁) hK)
    hVt tailFunds first
  have cost : Γ ⊢[PRAAx] (two*((P*K)*((P*K)*T*TwistThetaGaussianUniformCoefficientBudget.spatialError p h q A x)))*unit t ≐
      TwistThetaGaussianUniformCoefficientBudget.spatialError p h q A x*W := by
    unfold W weight
    ipra_ring
  have right := distance_radius_mono _ _ _ _ _ _ hD hVt (le_congr cost.eqSymm (.eqRefl _) namedFunds) second
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hVt left right)

#print axioms spatial_funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialFunding
