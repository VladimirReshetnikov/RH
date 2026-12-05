import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerTwistedCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalNonzeroCorrectionLower
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalFactorialEulerAccuracy
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerDirectShift
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerProductTransport

/-! A quantitative principal lower bound at every nonzero report
ordinate on a sequence of real abscissas decreasing to one. The raw
comparison cutoff may also pay a terminal corrected Taylor comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerOrdinateMargin

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianRationalHorner (canonical qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone reciprocal bound_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalLowerBounds (lower lower_congr inverse_bound reciprocal_identity_of_lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength)
open NonrealEulerDirectShift (denominator)
open NonrealEulerTwistedCorrection (rowStage)
open PrincipalFactorialEulerProduct (target minimum)
open PrincipalPrimeFactorTable (clocks)
open PrincipalTaylorCommonRowError (rawHead)
open FactorialLevelEulerProduct (modulus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareCap (q J H R : PTm n) := two*PrincipalNonzeroCorrectionLower.cap q J (two*H) R
def stepDen (q J H R L : PTm n) := denominator (num 12) L (squareCap q J H R)
def compactStepDen (q J H R L : PTm n) :=
  denominator (num 12) L (two*PrincipalNonzeroCorrectionLower.compactCap q J (two*H) R)

private def squareBound (compact : Bool) (q J H R : PTm n) : PTm n :=
  if compact then two*PrincipalNonzeroCorrectionLower.compactCap q J (two*H) R else squareCap q J H R

def factorialCutoff (E : PTm n) := minimum E + PrincipalFactorialEulerAccuracy.minimum (num 14) E

def phaseFloor (X M q E : PTm n) := rowStage q (fact M)+num 3 +
  (PrincipalFactorialEulerAccuracy.stage (num 14) M E+binaryLength (X*num 316)+num 7)

def doublePhase (M q J H S j E : PTm n) := rowStage q (fact M)+num 3+
  PrincipalNonzeroCorrectionLower.phaseFloor M q J (two*H) S (two*j) E

def weightFloor (X M q J H S j E p : PTm n) :=
  let T := S*E
  let Q := modulus q M
  let p₀ := PrincipalFactorialEulerProduct.phaseFloor M E
  let p₂ := doublePhase M q J H S j E
  clocks Q X p (T+S) T (j*E) (T*H) T +
    (clocks Q (PrincipalFactorialEulerProduct.length M E) p₀ (T+S) T zero zero T +
      PrincipalNonzeroCorrectionLower.weightFloor M q J (two*H) S (two*j) E p₂)

private theorem inverse_unit (w B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] lower w one B) :
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal w) w) qone (num 7) (unit (num 14)) := by
  have eq := (qmul_commutative (reciprocal w) w).eqTrans (reciprocal_identity_of_lower w one B (le_refl one) hB h)
  exact distance_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (distance_radius_mono_same
    (unit_positive _) (zero_le (num 7)) (distance_refl_zero qone _ (unit_positive _)))

private theorem target_ordinate (q M K p a b D u u' v v' : PTm n)
    (hu : Γ ⊢[PRAAx] u ≐ u') (hv : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] target q M K p a b u v D ≐ target q M K p a b u' v' D := by
  unfold target
  ipra_congr (GaussianEulerCorrection.correction (var 0) (PrincipalPrimeFactorTable.table
    (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)) : PTm 10)
    with [.eqRefl (modulus q M),.eqRefl q,.eqRefl (fact M),.eqRefl K,.eqRefl p,.eqRefl a,.eqRefl b,hu,hv,.eqRefl D]
    using [GaussianEulerCorrection.subst_correction,PrincipalPrimeFactorTable.subst_table]

private theorem lower_with (compact : Bool) (X p K q J H S j R L z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le (two*H) (J+num 8))
    (hz : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H))))
    (hcan : Γ ⊢[PRAAx] canonical z) :
    let E := denominator (num 12) L (squareBound compact q J H R)
    let T := S*E
    let M := factorialCutoff E
    let f := rawHead X q K p (T+S) T (j*E) (T*H) T
    (Γ ⊢[PRAAx] le (PrincipalFactorialEulerAccuracy.length (num 14) M E) X) →
    (Γ ⊢[PRAAx] le (phaseFloor X M q E) p) → (Γ ⊢[PRAAx] le (weightFloor X M q J H S j E p) K) →
    (Γ ⊢[PRAAx] distanceBounded f z L E) → (Γ ⊢[PRAAx] lower z L E) := by
  intro E T M f hX hp hK near
  let r := (num 14 : PTm n)
  let u := j*E
  let v := T*H
  let Q := modulus q M
  let p₀ := PrincipalFactorialEulerProduct.phaseFloor M E
  let p₂ := doublePhase M q J H S j E
  let U := target q M K p₀ (T+S) T zero zero T
  let V := target q M K p (T+S) T u v T
  let W := target q M K p₂ (T+S) T (two*u) (two*v) T
  let d := squareBound compact q J H R
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hT := positive_product _ _ hS hE
  have kV := le_trans (le_add_right _ _) hK
  have ks := le_trans (le_add_left _ _) hK
  have kU := le_trans (le_add_right _ _) ks
  have kW := le_trans (le_add_left _ _) ks
  have uL := PrincipalNonzeroCorrectionLower.zero_ordinate_lower M q S E p₀ K hq hS hE (le_add_right _ _) (le_refl _) kU
  have j₂ : Γ ⊢[PRAAx] le (two*j) (two*(S*(two*H))) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two hj)
  have wL : Γ ⊢[PRAAx] lower (target q M K p₂ (T+S) T ((two*j)*E) (T*(two*H)) T) one d := by
    cases compact with
    | false =>
      exact PrincipalNonzeroCorrectionLower.correction_lower M q J (two*H) S (two*j) E p₂ K R
        hq hS hE j₂ hH hR hz (le_add_right _ _) (le_add_left _ _) kW
    | true =>
      exact PrincipalNonzeroCorrectionLower.compact_lower M q J (two*H) S (two*j) E p₂ K R
        hq hS hE j₂ hH hR hz (le_add_right _ _) (le_add_left _ _) kW
  have sw : Γ ⊢[PRAAx] target q M K p₂ (T+S) T ((two*j)*E) (T*(two*H)) T ≐ W :=
    target_ordinate _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [u]; ipra_ring) (by dsimp only [v]; ipra_ring)
  have wl := lower_congr sw (.eqRefl _) (.eqRefl _) wL
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap E (T+S) T :=
    .andI (le_add_right _ _) (le_of_eq_add (d := zero) (by dsimp only [T]; ipra_ring))
  have prod := PrincipalFactorialEulerAccuracy.product_near_at r q M X K p (T+S) T u v T E hq hT hT hE gap
    (le_add_left _ _) hX (le_trans (le_add_left _ _) hp) kV
  have fUnit : Γ ⊢[PRAAx] distanceBounded (qmul f V) qone (num 7) (unit r) :=
    distance_radius_mono_same (unit_positive r) (le_of_eq_add (d := num 5) (by ipra_ring)) prod
  have hC := positive_product _ _ (Common.one_le_succ (num 23)) hE
  have hd : Γ ⊢[PRAAx] le one d := by
    cases compact <;> exact positive_product _ _ Common.one_le_two (positive_product _ _ (le_trans Common.one_le_two (le_add_right two _)) hR)
  have cap := PrincipalEulerTwistedCorrection.correction_cap q (fact M) K p₀ p p₂ (T+S) T u v T T hT hT
    (le_trans (le_add_right _ _) hp) (le_add_right _ _)
  have joint := NonrealEulerProductTransport.product_near_one_dyadic (reciprocal U) f (reciprocal W)
    U V W r (le_refl _) (inverse_unit U (num 24*E) hC uL) fUnit (inverse_unit W d hd wl)
  exact NonrealEulerDirectShift.center_lower (reciprocal U) f (reciprocal W) z _
    (num 12) L d (Common.one_le_succ (num 11)) hcan (GaussianRationalFiniteSum.sum_canonical _ _ _)
    (bound_congr (.eqRefl _) (by change _ ⊢[PRAAx] num 24*E ≐ two*(num 12*E); ipra_ring) (.eqRefl _)
      (inverse_bound U one (num 24*E) (le_refl one) hC uL))
    (inverse_bound W one d (le_refl one) hd wl) near cap joint

/-- At Re(s)=1+1/E the principal head and any canonical observation
within L/E have norm at least L/E. All three finite corrections have
been eliminated from the hypotheses. -/
theorem lower_near (X p K q J H S j R L z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le (two*H) (J+num 8))
    (hz : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H))))
    (hcan : Γ ⊢[PRAAx] canonical z) :
    let E := stepDen q J H R L
    let T := S*E
    let M := factorialCutoff E
    let f := rawHead X q K p (T+S) T (j*E) (T*H) T
    (Γ ⊢[PRAAx] le (PrincipalFactorialEulerAccuracy.length (num 14) M E) X) →
    (Γ ⊢[PRAAx] le (phaseFloor X M q E) p) → (Γ ⊢[PRAAx] le (weightFloor X M q J H S j E p) K) →
    (Γ ⊢[PRAAx] distanceBounded f z L E) → (Γ ⊢[PRAAx] lower z L E) := by
  exact lower_with false X p K q J H S j R L z hq hS hR hj hH hz hcan

/-- In particular the original principal head itself has the margin. -/
theorem head_lower (X p K q J H S j R L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le (two*H) (J+num 8))
    (hz : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H)))) :
    let E := stepDen q J H R L
    let T := S*E
    let M := factorialCutoff E
    let f := rawHead X q K p (T+S) T (j*E) (T*H) T
    (Γ ⊢[PRAAx] le (PrincipalFactorialEulerAccuracy.length (num 14) M E) X) →
    (Γ ⊢[PRAAx] le (phaseFloor X M q E) p) → (Γ ⊢[PRAAx] le (weightFloor X M q J H S j E p) K) →
    (Γ ⊢[PRAAx] lower f L E) := by
  intro E T M f hX hp hK
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  exact lower_near X p K q J H S j R L f hq hS hR hj hH hz (GaussianRationalFiniteSum.sum_canonical _ _ _)
    hX hp hK (distance_radius_mono_same hE (zero_le L) (distance_refl_zero f E hE))

/-- The compact correction cap removes the mass of the stored reference table from the displacement. -/
theorem compact_head_lower (X p K q J H S j R L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le (two*H) (J+num 8))
    (hz : Γ ⊢[PRAAx] le S (R*PrincipalPoleOrdinateFloor.height (two*j) (S*(two*H)))) :
    let E := compactStepDen q J H R L
    let T := S*E
    let M := factorialCutoff E
    let f := rawHead X q K p (T+S) T (j*E) (T*H) T
    (Γ ⊢[PRAAx] le (PrincipalFactorialEulerAccuracy.length (num 14) M E) X) →
    (Γ ⊢[PRAAx] le (phaseFloor X M q E) p) → (Γ ⊢[PRAAx] le (weightFloor X M q J H S j E p) K) →
    (Γ ⊢[PRAAx] lower f L E) := by
  intro E T M f hX hp hK
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  exact lower_with true X p K q J H S j R L f hq hS hR hj hH hz (GaussianRationalFiniteSum.sum_canonical _ _ _)
    hX hp hK (distance_radius_mono_same hE (zero_le L) (distance_refl_zero f E hE))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerOrdinateMargin
