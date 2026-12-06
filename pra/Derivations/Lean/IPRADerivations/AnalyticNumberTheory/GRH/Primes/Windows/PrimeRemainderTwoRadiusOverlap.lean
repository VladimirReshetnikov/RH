import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwoRadiusPropagation
import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation

/-! Transport the two-radius estimate to the next center. An explicit
overlap error allows independently computed local Taylor polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwoRadiusOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same)
open GaussianRationalHorner (evaluate qadd qmul subst_evaluate subst_qadd subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_same distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open PrimeRemainderCauchyScaledCircle (unitCircle evaluatedCircle subst_unitCircle subst_evaluatedCircle)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open PrimeRemainderTwoRadiusPropagation (inputPrecision subst_inputPrecision evaluate_from_two_circles)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def middleDisk (C p : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶ bounded (evaluate (Syn.shift C) (var 0)) one (unit (Syn.shift p)))
ipra_subst middleDisk [Syn.shift_subst,Syn.subst_shift]

def overlap (old new shift p : PTm n) : Fm PTm n := .all
  (bounded (var 0) one two ⟶
    distanceBounded (evaluate (Syn.shift new) (var 0))
      (evaluate (Syn.shift old) (qadd (Syn.shift shift) (var 0))) one (unit (Syn.shift p)))
ipra_subst overlap [Syn.shift_subst,Syn.subst_shift]

def stepPrecision (M k : PTm n) : PTm n := succ (inputPrecision M k)
ipra_subst stepPrecision

theorem middle_at (C p z : PTm n) (h : Γ ⊢[PRAAx] middleDisk C p)
    (hz : Γ ⊢[PRAAx] bounded z one one) : Γ ⊢[PRAAx] bounded (evaluate C z) one (unit p) := by
  ipra_elim h at z with [hz] using [middleDisk]

private theorem overlap_at (old new shift p z : PTm n) (h : Γ ⊢[PRAAx] overlap old new shift p)
    (hz : Γ ⊢[PRAAx] bounded z one two) : Γ ⊢[PRAAx]
    distanceBounded (evaluate new z) (evaluate old (qadd shift z)) one (unit p) := by
  ipra_elim h at z with [hz] using [overlap]

private theorem half_circle (z : PTm n) (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one two) z) one two :=
  bound_congr (.eqRefl _) (Common.mul_one_right one) (.eqRefl _)
    (bounded_product_one_right Common.one_le_two (radius_bounded one two Common.one_le_two) (GaussianRationalPowerAlgebra.unit_bounded z hz))

private theorem two_halves (x y : PTm n) (hx : Γ ⊢[PRAAx] bounded x one two)
    (hy : Γ ⊢[PRAAx] bounded y one two) : Γ ⊢[PRAAx] bounded (qadd x y) one one :=
  bounded_radius_mono _ _ _ _ _ Common.one_le_two (le_refl one)
    (le_congr (by ipra_ring) (one_mul two).eqSymm (le_refl two))
    (bounded_sum_same x y one one two Common.one_le_two hx hy)

/-- Use half the inner error for the previous disk and half for the
independently rounded overlap at the next center. -/
theorem inner_circle_from_overlap (old new shift M k : PTm n)
    (hs : Γ ⊢[PRAAx] bounded shift one two)
    (previous : Γ ⊢[PRAAx] middleDisk old (stepPrecision M k))
    (agree : Γ ⊢[PRAAx] overlap old new shift (stepPrecision M k)) :
    Γ ⊢[PRAAx] evaluatedCircle new (radiusPoint one two) one (unit (inputPrecision M k)) := by
  unfold evaluatedCircle
  ipra_enter [hz] with [hs,previous,agree] using [subst_unitCircle,subst_middleDisk,subst_overlap,subst_stepPrecision]
  let z : PTm (n+1) := var 0
  let x := qmul (radiusPoint one two) z
  let P := Syn.shift old
  let Q := Syn.shift new
  let s := Syn.shift shift
  let p := inputPrecision (Syn.shift M) (Syn.shift k)
  let Δ := unitCircle z :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] bounded x one two := half_circle z hz
  have base := middle_at P (succ p) (qadd s x) previous (two_halves s x hs h)
  have near := overlap_at P Q s (succ p) x agree h
  have both := norm_from_distance_same (unit_positive (succ p)) near base
  have pay : Δ ⊢[PRAAx] le ((one+one)*unit p) (one*unit (succ p)) :=
    le_congr (by ipra_ring) ((one_mul _).eqTrans ((pw_succ two p).eqTrans (mul_comm _ _))).eqSymm
      (le_refl (two*unit p))
  exact bounded_radius_mono _ _ _ _ _ (unit_positive (succ p)) (unit_positive p) pay both

theorem disk_from_two_circles (C d M k : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (inner : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint one two) one (unit (inputPrecision M k)))
    (outer : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint two one) M one) :
    Γ ⊢[PRAAx] middleDisk C k := by
  unfold middleDisk
  ipra_enter [hz] with [hC,hcan,inner,outer] using
    [subst_length,subst_canonicalCoefficients,subst_evaluatedCircle,subst_radiusPoint,subst_unit,subst_inputPrecision]
  exact evaluate_from_two_circles (Syn.shift C) (Syn.shift d) (var 0) (Syn.shift M) (Syn.shift k)
    hC hcan hz inner outer

/-- A radius-one disk about the next normalized center inherits the
paid accuracy, with the same fixed outer bound for the new chart. -/
theorem propagate (old new shift d M k : PTm n) (hC : Γ ⊢[PRAAx] length new ≐ succ d)
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients new d (succ d))
    (hs : Γ ⊢[PRAAx] bounded shift one two)
    (previous : Γ ⊢[PRAAx] middleDisk old (stepPrecision M k))
    (agree : Γ ⊢[PRAAx] overlap old new shift (stepPrecision M k))
    (outer : Γ ⊢[PRAAx] evaluatedCircle new (radiusPoint two one) M one) :
    Γ ⊢[PRAAx] middleDisk new k :=
  disk_from_two_circles new d M k hC hcan (inner_circle_from_overlap old new shift M k hs previous agree) outer

/-- If the next coefficient buffer is the literal rational translation,
the overlap holds at every requested precision. -/
theorem exact_translation_overlap (C d shift p : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] overlap C (GaussianRationalTranslation.translated C d shift) shift p := by
  unfold overlap
  ipra_enter [live] with [hC] using [subst_length,GaussianRationalTranslation.subst_translated]
  let z : PTm (n+1) := var 0
  let P := Syn.shift C
  let D := Syn.shift d
  let s := Syn.shift shift
  let q := evaluate P (qadd s z)
  let b := unit (Syn.shift p)
  let Δ := bounded z one two :: Γ.map Fm.shift
  have e := GaussianRationalTranslation.translation_evaluation P D s z hC
  have hb : Δ ⊢[PRAAx] le one b := unit_positive (Syn.shift p)
  have h := GaussianRationalDistanceOrder.distance_radius_mono_same hb (zero_le one) (distance_refl_zero q b hb)
  exact distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwoRadiusOverlap
