import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedLowOrdinateCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedReportCollarGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalUniformCollar
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! A fixed pair of charts covers the whole vertical segment from
minus eight to eight on the line of real part one. A short ordinate is
paid by the actual real-character axis floor, and the separated region
by the compact principal-square Euler estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open RetainedEulerCenterReadback (center lipschitz stepDenFor step_positive)
open RetainedOffAxisReportCollar (doubledChart)
open RetainedLowOrdinateCoordinates (localRow row_bounds center_recenter)
open RetainedCenterVertexCollar (vertex_source)
open PrincipalPoleOrdinateFloor (height)
open QuadraticRightBoxGrid (centeredVertex)
open GeneratedExponentTables (count)
open GeneratedCharacterSquareDecision (principalSquare square_cases witness)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rate (q : PTm n) := num 8*q*lipschitz q zero
def realDen (q : PTm n) := RetainedPrincipalSquareCenter.shift true q zero (doubledChart zero) (num 8) (rate q)
def nonrealDen (q : PTm n) := stepDenFor true q zero (doubledChart zero)
def denominator (q : PTm n) := maximum (num 8*q) (maximum (realDen q) (nonrealDen q))

def sourceClock (q o S j : PTm n) :=
  RetainedRealAxisCenter.centerClock q+(RetainedPrincipalSquareMargin.clock true q o zero
    (doubledChart zero) S (num 8) j (rate q)+
    RetainedNonrealOrdinateCenter.centerClockFor true q o zero (doubledChart zero) S (num 8) j)

def targetClock (q o J S H j : PTm n) :=
  sourceClock q o S (localRow S H (num 8) j)+binaryLength (two*RetainedCenterChartAgreement.shift q zero J (denominator q))

def radiusDenominator (q J : PTm n) := two*denominator q*lipschitz q J

theorem denominator_positive (q : PTm n) : Γ ⊢[PRAAx] le one (denominator q) :=
  le_trans (step_positive true q zero (doubledChart zero))
    (le_trans (maximum_right (realDen q) (nonrealDen q)) (maximum_right (num 8*q) _))

theorem radius_positive (q J : PTm n) : Γ ⊢[PRAAx] le one (radiusDenominator q J) := by
  ipra_pos [denominator_positive q] using [radiusDenominator, lipschitz]

private theorem real_near (q o S j t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] principalSquare q o) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*num 8)))
    (ord : Γ ⊢[PRAAx] le (rate q*height (two*j) (S*(two*num 8))) S)
    (ht : Γ ⊢[PRAAx] le (RetainedRealAxisCenter.centerClock q) t) :
    Γ ⊢[PRAAx] lower (center t q o zero S (num 8) j) one (num 8*q) := by
  let D := num 4*q
  let R := rate q
  let a : PTm n := centeredVertex zero one zero one zero
  let b := centeredVertex zero S (num 8) S j
  let U := center t q o zero one zero zero
  let V := center t q o zero S (num 8) j
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos [hq] using [D]
  have hR : Γ ⊢[PRAAx] le one R := by ipra_pos [hq] using [R, rate, lipschitz]
  have e0 : Γ ⊢[PRAAx] height S S ≐ zero := (congrAdd (le_refl S) (le_refl S)).eqTrans (zero_add _)
  have horiz : Γ ⊢[PRAAx] le (two*R*height S S) S :=
    le_congr ((congrMul (.eqRefl _) e0).eqTrans (mul_zero _)).eqSymm (.eqRefl _) (zero_le S)
  have circle := RetainedReportCollarGeometry.within_axis_of_strip S (num 8) S j R horiz ord
  have aSource := vertex_source q o zero one zero one zero hq ho (le_refl _)
    (by ipra_le!) (by ipra_le!) (zero_le _) (zero_le _)
  have bSource := vertex_source q o zero S (num 8) S j hq ho hS
    (by ipra_le!) (by ipra_le!) hj (le_add_left _ _)
  have nearby := RetainedTaylorValueLipschitz.name_distance t q o zero a b R aSource bSource hR
    (RetainedAxisGridDistance.distance_to_axis zero S (num 8) S j R hS hR circle)
  have cap := distance_radius_mono U V (RetainedTaylorValueLipschitz.cap q zero) R (one*one) (two*D)
    hR (by ipra_pos [hD]) (by ipra_le! using [D, R, rate, lipschitz]) (distance_symmetric V U _ R hR nearby)
  have lower4 := PrincipalRawPoleSample.lower_weaken U one D two (num 8*q) hD (by ipra_pos [hq])
    (by ipra_le! using [D]) (RetainedRealAxisCenter.center_lower q o zero t (Common.pos_of_one_le hq) ho hc ht)
  exact lower_congr (.eqRefl _) (.eqRefl _) (by dsimp only [D]; ipra_ring)
    (lower_after_relative_error U V one D one hD (le_refl one) lower4 cap)

private theorem local_lower (q o S j t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*num 8)))
    (ht : Γ ⊢[PRAAx] le (sourceClock q o S j) t) :
    Γ ⊢[PRAAx] lower (center t q o zero S (num 8) j) one (denominator q) := by
  let B := denominator q
  let R := rate q
  let Y := height (two*j) (S*(two*num 8))
  let E := realDen q
  let F := nonrealDen q
  let L := lipschitz q zero
  let r := witness q o
  let k := RetainedPrincipalSquareMargin.clock true q o zero (doubledChart zero) S (num 8) j R
  let k' := RetainedNonrealOrdinateCenter.centerClockFor true q o zero (doubledChart zero) S (num 8) j
  have hB := denominator_positive (Γ := Γ) q
  have hK := le_trans (le_add_left (k+k') (RetainedRealAxisCenter.centerClock q)) ht
  have hR : Γ ⊢[PRAAx] le one R := by ipra_pos [hq] using [R, rate, lipschitz]
  have cover : Γ ⊢[PRAAx] le (two*num 8) (doubledChart zero+num 8) := by ipra_le! using [doubledChart]
  have erl : Γ ⊢[PRAAx] le E B := le_trans (maximum_left E F) (maximum_right _ _)
  have erl' : Γ ⊢[PRAAx] le F B := le_trans (maximum_right E F) (maximum_right _ _)
  ipra_rcases square_cases q o as square | ⟨nr1, nr2⟩ with *
  · ipra_rcases lt_or_le (R*Y) S as hlt | hle with *
    · exact PrincipalRawPoleSample.lower_weaken _ one B one (num 8*q) hB (by ipra_pos [hq])
        (mul_le_mul_left one (maximum_left _ _)) (real_near q o S j t hq ho square hS hj
          (le_of_lt hlt) (le_trans (le_add_right _ _) ht))
    · exact PrincipalRawPoleSample.lower_weaken _ one B L E hB (Common.one_le_succ _)
        (Common.mul_le_mul (le_add_right one _) erl)
        (RetainedPrincipalSquareMargin.center_lower_with true t q o zero (doubledChart zero) S (num 8) j R
          hq ho square hS hj (le_add_left _ _) cover hR hle (le_trans (le_add_right _ _) hK))
  · exact PrincipalRawPoleSample.lower_weaken _ one B L F hB (step_positive true q zero (doubledChart zero))
      (Common.mul_le_mul (le_add_right one _) erl')
      (RetainedNonrealOrdinateCenter.center_lower_with true t q o r zero (doubledChart zero) S (num 8) j hq ho
        nr1 nr2 hS hj (le_add_left _ _) cover (le_trans (le_add_left _ _) hK))

/-- The original chart inherits a modulus-only center lower bound on
the whole physical ordinate interval [-8,8]. -/
theorem center_lower (q o J S H j t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (lo : Γ ⊢[PRAAx] le (S*H) (j+S*num 8))
    (hi : Γ ⊢[PRAAx] le j (S*H+S*num 8)) (ht : Γ ⊢[PRAAx] le (targetClock q o J S H j) t) :
    Γ ⊢[PRAAx] lower (center t q o J S H j) one (two*denominator q) := by
  let k := localRow S H (num 8) j
  ipra_rcases row_bounds S H (num 8) j lo hi as ⟨r1, r2⟩
  have src := local_lower q o S k t hq ho hS r2 (le_trans (le_add_right _ _) ht)
  have v := RetainedCenterChartAgreement.center_transfer t q o zero J S (num 8) k (denominator q) hq ho hS r2
    (le_add_left _ _) (le_add_left _ _) (denominator_positive q) (le_trans (le_add_left _ _) ht) src
  exact lower_congr (center_recenter t q o J S H (num 8) j k hS r1).eqSymm (.eqRefl _) (.eqRefl _) v

theorem scaled_lower (q o J S H j t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (lo : Γ ⊢[PRAAx] le (S*H) (j+S*num 8))
    (hi : Γ ⊢[PRAAx] le j (S*H+S*num 8)) (ht : Γ ⊢[PRAAx] le (targetClock q o J S H j) t) :
    Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) (radiusDenominator q J) :=
  PrincipalRawPoleSample.lower_weaken _ _ _ _ _ (radius_positive q J) (by ipra_pos [denominator_positive q])
    (by ipra_le! using [radiusDenominator]) (center_lower q o J S H j t hq ho hS lo hi ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateMargin
