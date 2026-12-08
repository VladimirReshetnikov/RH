import IPRADerivations.Analysis.Gamma.CriticalPoints.PositiveMinimum.Chords.GaussianGammaMinimumChordReadback
import IPRADerivations.Analysis.Names.Rates.DifferenceQuotients.GaussianNamedDifferenceQuotient

/-!
# The strong Gamma chord as a comparison of named differences

The exact normalized product of W and the center difference has the same
cofinal order as the explicit finite comparison. The output retains the
original two independent observation clocks of the normalized names.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.GaussianGammaMinimumChordDifference

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaMinimumChord (centerData center_source margin)
open GaussianGammaMinimumChordReadback (difference_at)
open GaussianNameArithmetic (addF addData add_fast)
open GaussianNameRingLaws (add_sample_error sum_right_error three)
open GaussianNamedNaturalScaleOrder (cost)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianNamedRealOrderEnvelope (envelope order_from_envelope)
open GaussianNaturalScaleProductName (productF productData)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianStirlingGammaLogarithm (logGammaF logGammaData log_gamma_regular)
open GaussianStirlingGlobalBounds (small_join)
open RationalValueBounds (upper upper_congr upper_of_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => constantF
local notation "G" => logGammaF
local notation "lg" => logGammaData

abbrev differenceF : PR 2 := GaussianNamedDifference.nameF G G
abbrev scaledDifferenceF : PR 2 := productF differenceF
abbrev lowerF : PR 2 := addF C scaledDifferenceF

def centerDifferenceData (a c b W : PTm n) : PTm n :=
  GaussianNamedDifference.data (centerData a c b W) (lg a b)

def targetDifferenceData (a c b : PTm n) : PTm n :=
  GaussianNamedDifference.data (lg c b) (lg a b)

def lowerData (a c b M W : PTm n) : PTm n :=
  addData (margin a c b M) (productData differenceF W (centerDifferenceData a c b W))

def budget (a c b W : PTm n) : PTm n :=
  GaussianGammaMinimumChordReadback.budget a c b W+cost differenceF W (centerDifferenceData a c b W)+num 6*W+num 9

ipra_subst centerDifferenceData
ipra_subst targetDifferenceData
ipra_subst lowerData
ipra_subst budget

theorem target_regular (a c b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx] pointCN differenceF (targetDifferenceData a c b) :=
  GaussianNamedDifference.name_regular G G _ _ (log_gamma_regular c b (.andI hc hb)) (log_gamma_regular a b (.andI ha hb))

theorem center_regular (a c b W : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le two W) :
    Γ ⊢[PRAAx] pointCN differenceF (centerDifferenceData a c b W) :=
  GaussianNamedDifference.name_regular G G _ _
    (log_gamma_regular _ _ (center_source a c b W hc hb hW)) (log_gamma_regular a b (.andI ha hb))

theorem lower_regular (a c b M W : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le two W) : Γ ⊢[PRAAx] pointCN lowerF (lowerData a c b M W) :=
  add_fast C scaledDifferenceF _ _ (constant_regular _)
    (GaussianNamedNaturalScaleOrder.regular differenceF W _ (center_regular a c b W ha hc hb hW))

theorem sample_envelope (p a c b M W : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hc : Γ ⊢[PRAAx] le one c) (hb : Γ ⊢[PRAAx] le one b)
    (haM : Γ ⊢[PRAAx] le a (M*b)) (hcM : Γ ⊢[PRAAx] le c (M*b)) (hW : Γ ⊢[PRAAx] le two W) :
    Γ ⊢[PRAAx] upper (fstT (ap2 lowerF p (lowerData a c b M W)))
      (fstT (ap2 differenceF p (targetDifferenceData a c b))) (budget a c b W) (unit p) := by
  let m := margin a c b M
  let z := centerDifferenceData a c b W
  let Q := qsub (ap2 G p (centerData a c b W)) (ap2 G p (lg a b))
  have hP := unit_positive (Γ := Γ) p
  have hx := log_gamma_regular a b (.andI ha hb)
  have hD := center_regular a c b W ha hc hb hW
  have scaleError := distance_triangle_same _ _ _ _ _ _ hP
    (GaussianNamedNaturalScaleOrder.sample_error differenceF W z p hD)
    (distance_congr (natScale_as_product W _).eqSymm (natScale_as_product W Q).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianNamedDifferenceQuotient.scale_distance _ _ _ _ _ _ hP (GaussianNamedNaturalScale.natural_point_bound W)
        (GaussianNamedDifference.sample_error G G (centerData a c b W) (lg a b) p
          (log_gamma_regular _ _ (center_source a c b W hc hb hW)) hx)))
  have addError := distance_congr (.eqRefl _) (qadd_congr (constant_at p m) (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (add_sample_error C scaledDifferenceF m (productData differenceF W z) p (constant_regular m)
      (GaussianNamedNaturalScaleOrder.regular differenceF W z hD))
  have front := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hP
    (distance_triangle_same _ _ _ _ _ _ hP addError (sum_right_error m _ _ _ _ hP scaleError)))
  have back := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hP
    (distance_symmetric _ _ _ _ hP (GaussianNamedDifference.sample_error G G (lg c b) (lg a b) p
      (log_gamma_regular c b (.andI hc hb)) hx)))
  exact upper_congr (.eqRefl _) (.eqRefl _) (by unfold budget three; ipra_ring) (.eqRefl _)
    (small_join _ _ _ _ _ p (small_join _ _ _ _ _ p front (difference_at p a c b M W ha hc hb haM hcM hW)) back)

theorem difference_order (a c b M W : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hc : Γ ⊢[PRAAx] le one c) (hb : Γ ⊢[PRAAx] le one b)
    (haM : Γ ⊢[PRAAx] le a (M*b)) (hcM : Γ ⊢[PRAAx] le c (M*b)) (hW : Γ ⊢[PRAAx] le two W) :
    Γ ⊢[PRAAx] realOrder lowerF differenceF (lowerData a c b M W) (targetDifferenceData a c b) := by
  refine order_from_envelope _ _ _ _ (budget a c b W)
    (lower_regular a c b M W ha hc hb hW) (target_regular a c b ha hc hb) ?_
  ipra_enter with [hsa := ha, hsc := hc, hsb := hb, hsaM := haM, hscM := hcM, hsW := hW] using [one, two]
  simpa [envelope,Syn.shift] using sample_envelope (var 0) (Syn.shift a) (Syn.shift c) (Syn.shift b)
    (Syn.shift M) (Syn.shift W) hsa hsc hsb hsaM hscM hsW

end LeanProofs.IPRA.Analysis.GaussianGammaMinimumChordDifference
