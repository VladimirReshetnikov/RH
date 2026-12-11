import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRationalBlaschke
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Strict Mercator radii of the literal counted-disk factors -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd canonical represents positive_product)
open GaussianRationalMetric (bounded bounded_iff qsub qnegative qnegative_represents)
open GaussianRationalReciprocal
  (qone reciprocal reciprocal_represents inverseNumerator bounded_product bounded_negative bound_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalConjugation (point point_bound)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm radius_bounded radius_represents)
open ComplexLogarithmRemainder (normSq normSq_scale normSq_mul normSq_neg mul)
open CountedDiskRationalBlaschke (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitDenominator (E : PTm n) : PTm n := two*(E*E)
def unitNumerator (E : PTm n) : PTm n := two*pred (E*E)+one

/-- A strict cleared squared inequality computes a rational
contraction radius for the same represented Gaussian point. -/
theorem radius_of_strict (q g E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (rep : Γ ⊢[PRAAx] represents q g E) (h : Γ ⊢[PRAAx] lt (normSq g) (E*E)) :
    Γ ⊢[PRAAx] le one (unitDenominator E) ⋏ lt (unitNumerator E) (unitDenominator E) ⋏
      bounded q (unitNumerator E) (unitDenominator E) := by
  let t := pred (E*E)
  let N := unitDenominator E
  let R := unitNumerator E
  have hEE : Γ ⊢[PRAAx] le one (E*E) := positive_product _ _ hE hE
  have hN : Γ ⊢[PRAAx] le one N := positive_product two (E*E) (Common.one_le_succ one) hEE
  have hE' : Γ ⊢[PRAAx] E*E ≐ succ t := Common.pos_of_one_le hEE
  have readN : Γ ⊢[PRAAx] N ≐ two*succ t := congrMul (.eqRefl two) hE'
  have readR : Γ ⊢[PRAAx] succ R ≐ two*succ t := by
    dsimp only [R, unitNumerator, t]
    ipra_ring
  have ltRN : Γ ⊢[PRAAx] lt R N := le_congr (.eqRefl _) (readR.eqTrans readN.eqSymm) (le_refl (succ R))
  have small : Γ ⊢[PRAAx] le (normSq g) t := Order.le_of_lt_succ (lt_congr (.eqRefl _) hE' h)
  have exactPad : Γ ⊢[PRAAx] (N*N)*t+(E*E) ≐ (R*R)*(E*E) := by
    dsimp only [N, R, unitDenominator, unitNumerator, t]
    ipra_rw [hE', pred_succ]
    ipra_ring
  have room : Γ ⊢[PRAAx] le ((N*N)*t) ((R*R)*(E*E)) := by ipra_le! with [exactPad]
  exact .andI hN (.andI ltRN
    ((bounded_iff q g E R N hE hN rep).iffMpr (le_trans (mul_le_mul_left (N*N) small) room)))

def circleRadius : PTm n := radiusPoint (num 14) (num 15)
def chartPoint (ξ : PTm n) : PTm n := qmul circleRadius ξ

def selectedSlope (a : PTm n) : PTm n := qnegative (qmul (point a) circleRadius)
def outsideSlope (a : PTm n) : PTm n := qnegative (qmul circleRadius (reciprocal a))

def outerDenominator (a : PTm n) : PTm n := num 15*normSq (rawGaussian a)
def outerNumerator (a : PTm n) : PTm n := unitNumerator (outerDenominator a)
def outerRadius (a : PTm n) : PTm n := unitDenominator (outerDenominator a)

def outsideCut (a : PTm n) : Fm PTm n :=
  lt (num 196*(rawDen a*rawDen a)) (num 225*normSq (rawGaussian a))

private theorem radius_positive : Γ ⊢[PRAAx] le one (num 15 : PTm n) := Common.one_le_succ (num 14)

theorem selected_radius (a : PTm n) (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15)) :
    Γ ⊢[PRAAx] bounded (selectedSlope a) (num 196) (num 225) := by
  have p : Γ ⊢[PRAAx] le one (num 15) := radius_positive
  have b := bounded_product (point a) circleRadius (num 14) (num 15) (num 14) (num 15) p p
    (point_bound a _ _ p ha) (radius_bounded _ _ p)
  exact bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (bounded_negative _ _ _ (positive_product _ _ p p) b)

theorem selected_affine (a ξ : PTm n) :
    Γ ⊢[PRAAx] qadd qone (qmul (selectedSlope a) ξ) ≐ denominator a (chartPoint ξ) := by
  ipra_gauss_eq using [selectedSlope, chartPoint, denominator]

/-- The complement of the original weak inside-circle test supplies the strict outside radius. -/
theorem outside_of_not_inside (a : PTm n) (ha : Γ ⊢[PRAAx] neg (bounded a (num 14) (num 15))) :
    Γ ⊢[PRAAx] outsideCut a := by
  let E := rawDen a
  let G := normSq (rawGaussian a)
  have read : Γ ⊢[PRAAx] Fm.iff (bounded a (num 14) (num 15))
      (le ((num 15*num 15)*G) ((num 14*num 14)*(E*E))) :=
    bounded_iff _ _ _ _ _ (raw_den_positive a) radius_positive (raw_represents a)
  ipra_rcases lt_or_le (num 196*(E*E)) (num 225*G) as hlt | hle with [ha, read]
  · exact hlt
  · exact .botE _ (.impE ha (read.iffMpr (by ipra_le! with [hle])))

private theorem outside_nonzero (a : PTm n) (h : Γ ⊢[PRAAx] outsideCut a) :
    Γ ⊢[PRAAx] le one (normSq (rawGaussian a)) := by
  let G := normSq (rawGaussian a)
  refine .orE (lt_or_le zero G) Prf.hyp0 ?_
  let Δ := le G zero :: Γ
  have e : Δ ⊢[PRAAx] G ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
  have bad : Δ ⊢[PRAAx] lt (num 196*(rawDen a*rawDen a)) zero :=
    lt_congr (.eqRefl _) ((congrMul (.eqRefl _) e).eqTrans (by ipra_ring)) h.wk
  exact lt_irrefl zero _ (lt_of_le_of_lt (zero_le _) bad)

/-- The reciprocal affine factor of each strictly unselected zero
has a strict rational unit-disk radius computed from its exact code. -/
theorem outside_radius (a : PTm n) (h : Γ ⊢[PRAAx] outsideCut a) :
    Γ ⊢[PRAAx] le one (outerRadius a) ⋏ lt (outerNumerator a) (outerRadius a) ⋏
      bounded (outsideSlope a) (outerNumerator a) (outerRadius a) := by
  let E := rawDen a
  let A := rawGaussian a
  let G := normSq A
  let g := ComplexLogarithmRemainder.neg (mul (radiusNumerator (num 14)) (inverseNumerator a))
  let D := outerDenominator a
  have hG : Γ ⊢[PRAAx] le one G := outside_nonzero a h
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ radius_positive hG
  have rep : Γ ⊢[PRAAx] represents (outsideSlope a) g D :=
    qnegative_represents _ _ _ (GaussianRationalHorner.qmul_represents _ _ _ _ _ _ radius_positive hG
      (radius_represents _ _ radius_positive) (reciprocal_represents a hG))
  have gn : Γ ⊢[PRAAx] normSq g ≐ (num 196*(E*E))*G := by
    dsimp only [g, inverseNumerator, E, G, A]
    refine (normSq_neg _).eqTrans ((normSq_mul _ _).eqTrans ?_)
    exact (congrMul (radius_numerator_norm _)
      ((normSq_scale _ _).eqTrans (congrMul (.eqRefl _) (GaussianRationalReciprocal.norm_conjugate _)))).eqTrans
      (by ipra_ring)
  have gap : Γ ⊢[PRAAx] lt (normSq g) (D*D) := by
    dsimp only [D, outerDenominator, G, A]
    exact lt_congr gn.eqSymm (by ipra_ring) (Order.mul_lt_mul_right hG h)
  exact radius_of_strict (outsideSlope a) g D hD rep gap

/-- At a larger common denominator the same factor is bounded by
the radius one minus the reciprocal of that denominator. -/
theorem common_radius (q R N D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hND : Γ ⊢[PRAAx] le N D)
    (hRN : Γ ⊢[PRAAx] lt R N) (hq : Γ ⊢[PRAAx] bounded q R N) :
    Γ ⊢[PRAAx] bounded q (pred D) D := by
  have hD := le_trans hN hND
  have beforeAdding : Γ ⊢[PRAAx] le (R*D) (pred D*N) := by
    ipra_le! with [hND, mul_le_mul_right D hRN, Common.pos_of_one_le hD]
  exact GaussianCoefficientNameBounds.bounded_radius_mono q R N (pred D) D
    hN hD beforeAdding hq

/-- The unselected factor splits into its center value and the affine
factor with the computed strict radius. -/
theorem outside_affine (a ξ : PTm n) (ha : Γ ⊢[PRAAx] canonical a)
    (h : Γ ⊢[PRAAx] outsideCut a) :
    Γ ⊢[PRAAx] qmul (qnegative a) (qadd qone (qmul (outsideSlope a) ξ)) ≐
      qsub (chartPoint ξ) a := by
  let _ := ha
  have hpos : Γ ⊢[PRAAx] le one (GaussianRationalReciprocal.normNumerator a) := outside_nonzero a h
  ipra_gauss_eq with [hpos] using [outsideSlope, chartPoint]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorFactor
