import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNormalizedChart
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDerivative
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivativeDilation
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality

/-! Exact differentiation of the physical recentering of an actual
rational Horner chart. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartDerivativeTransport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate qadd qmul canonical horner_canonical qmul_canonical)
open GaussianRationalSyntheticDivision (quotient qadd_congr qmul_congr)
open GaussianRationalTranslation (translated translated_length translated_canonical subst_translated
  evaluate_congr translation_evaluation ascending_coefficient)
open GaussianRationalTranslationStages (stage stage_succ stage_zero remaining)
open GaussianRationalHornerDerivative (prefixF)
open GaussianRationalPolynomialDilation (dilated dilated_length)
open GaussianRationalTravelScaling (radius inverse ratio inverse_radius)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalReciprocal (qone)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteGridIdentity (gridPoint)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_equal)
open PrimeRemainderNormalizedChart (physicalChart)
open PrincipalRightRawDerivative (derivative_eq_quotient_at_base)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem point_congr (C : PTm n) {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate C u ≐ GaussianRationalHornerDerivative.evaluate C v :=
  congrAp3 prefixF (.eqRefl (length C)) (.eqRefl C) h

private theorem derivative_canonical (C d u : PTm n) (hl : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] canonical (GaussianRationalHornerDerivative.evaluate C u) :=
  GaussianRationalHorner.canonical_congr (derivative_eq_quotient_at_base C u d hl) (horner_canonical _ _ _)

private theorem linear_row (C d z : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] entry (translated C d z) (monus d one) ≐ GaussianRationalHornerDerivative.evaluate C z := by
  have st := stage_succ (Γ := Γ) C d z zero
  have q : Γ ⊢[PRAAx] quotient (stage C d z zero) z (remaining d zero) ≐ quotient C z d := by
    unfold remaining
    ipra_congr (quotient (var 0) (var 1) (var 2) : PTm 3)
      with [stage_zero C d z,.eqRefl z,monus_zero d]
  exact (ascending_coefficient C d z one hd).eqTrans
    ((evaluate_congr (st.eqTrans q) (.eqRefl z)).eqTrans (derivative_eq_quotient_at_base C z d hC).eqSymm)

private theorem repeated_translation_evaluation (C d z u v : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (translated (translated C d z) d u) v ≐ evaluate (translated C d (qadd z u)) v :=
  (translation_evaluation _ _ _ _ (translated_length C d z)).eqTrans
    ((translation_evaluation C d z (qadd u v) hC).eqTrans
      ((evaluate_congr (.eqRefl C) (qadd_associative z u v).eqSymm).eqTrans
        (translation_evaluation C d (qadd z u) v hC).eqSymm))

/-- The first coefficient after two translations is the first coefficient
after translation by the sum, since both actual buffers agree on the grid. -/
theorem translated_derivative (C d z u : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate (translated C d z) u ≐
      GaussianRationalHornerDerivative.evaluate C (qadd z u) := by
  let L := translated (translated C d z) d u
  let R := translated C d (qadd z u)
  have samples : Γ ⊢[PRAAx] gridEqual L R d := by
    refine .allI (.impI ?_)
    let sh (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := le i (sh d) :: Γ.map Fm.shift
    have ls : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hC.shift.wk
    simpa only [Δ,i,sh,Syn.shift,L,R,subst_translated,GaussianRationalHorner.subst_qadd] using
      repeated_translation_evaluation (sh C) (sh d) (sh z) (sh u) (gridPoint i) ls
  have e := coefficient_equal L R d (monus d one) (translated_length _ _ _) (translated_length _ _ _)
    (translated_canonical _ _ _) (translated_canonical _ _ _) samples (Common.monus_le_self _ _)
  exact (linear_row (translated C d z) d u (translated_length C d z) hd).eqSymm.eqTrans
    (e.eqTrans (linear_row C d (qadd z u) hC hd))

private theorem dilated_derivative (C d A B u : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hu : Γ ⊢[PRAAx] canonical u) :
    Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate (dilated C d (radius A B)) u ≐
      qmul (radius A B) (GaussianRationalHornerDerivative.evaluate C (qmul (radius A B) u)) := by
  let r := radius A B
  let I := inverse A B
  let E := dilated C d r
  let z := qmul r u
  let v := GaussianRationalHornerDerivative.evaluate E u
  have i := inverse_radius A B hA hB
  have atU : Γ ⊢[PRAAx] ratio A B z ≐ u := qmul_roundtrip I r u i hu
  have dr := GaussianRationalHornerDerivativeDilation.derivative_unscaled C d A B z hC hA hB
  have rule : Γ ⊢[PRAAx] qmul I v ≐ GaussianRationalHornerDerivative.evaluate C z :=
    (qmul_congr (.eqRefl _) (point_congr E atU.eqSymm)).eqTrans dr
  have vCan : Γ ⊢[PRAAx] canonical v := derivative_canonical E d u (dilated_length C d r)
  exact (qmul_roundtrip r I v ((qmul_commutative r I).eqTrans i) vCan).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) rule)

private theorem product_radius (A B : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qmul (radius A B) (radius one A) ≐ radius one B :=
  (radius_multiply A B one A hB hA).eqTrans ((radius_congr (mul_comm A one) (.eqRefl _)).eqTrans
    (GaussianEulerIncompleteFactorialDenominator.radius_rescale one B A hB hA))

private theorem physical_argument (A B z u : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qmul (radius A B) (qadd (ratio A B z) (qmul (radius one A) u)) ≐
      qadd z (qmul (radius one B) u) := by
  let r := radius A B
  let I := inverse A B
  let s := radius one A
  have l : Γ ⊢[PRAAx] qmul r (ratio A B z) ≐ z :=
    qmul_roundtrip r I z ((qmul_commutative r I).eqTrans (inverse_radius A B hA hB)) hz
  have h : Γ ⊢[PRAAx] qmul r (qmul s u) ≐ qmul (radius one B) u :=
    (qmul_associative r s u).eqSymm.eqTrans (qmul_congr (product_radius A B hA hB) (.eqRefl _))
  exact (qmul_add r (ratio A B z) (qmul s u)).eqTrans (qadd_congr l h)

/-- The normalized chart derivative, in physical units, is the derivative
of the original stored polynomial evaluated at the physical query. -/
theorem physical_chart_slope (C d z p B u : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] canonical z) (hu : Γ ⊢[PRAAx] canonical u) :
    Γ ⊢[PRAAx] qmul (radiusPoint B one) (GaussianRationalHornerDerivative.evaluate (physicalChart C d z p B) u) ≐
      GaussianRationalHornerDerivative.evaluate C (qadd z (qmul (radiusPoint one B) u)) := by
  let A := succ p
  let r := radius A B
  let s := radius one A
  let Y := dilated C d r
  let T := translated Y d (ratio A B z)
  let v := qmul s u
  let w := qadd (ratio A B z) v
  let x := qadd z (qmul (radius one B) u)
  let m := radius one B
  let b := radius B one
  let F := GaussianRationalHornerDerivative.evaluate C x
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_succ p
  have outer : Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate (physicalChart C d z p B) u ≐
      qmul s (GaussianRationalHornerDerivative.evaluate T v) :=
    dilated_derivative T d one A u (translated_length Y d (ratio A B z)) (le_refl one) hA hu
  have shift : Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate T v ≐
      GaussianRationalHornerDerivative.evaluate Y w :=
    translated_derivative Y d (ratio A B z) v (dilated_length C d r) hd
  have inner : Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate Y w ≐ qmul r F :=
    (dilated_derivative C d A B w hC hA hB (GaussianRationalHorner.qadd_canonical _ _)).eqTrans
      (qmul_congr (.eqRefl _) (point_congr C (physical_argument A B z u hA hB hz)))
  have exactFactor : Γ ⊢[PRAAx] qmul s r ≐ m :=
    (qmul_commutative s r).eqTrans (product_radius A B hA hB)
  have unscaled : Γ ⊢[PRAAx] qmul b (qmul m F) ≐ F :=
    qmul_roundtrip b m F ((qmul_commutative b m).eqTrans (inverse_radius B one hB (le_refl one)))
      (derivative_canonical C d x hC)
  exact (qmul_congr (.eqRefl b) (outer.eqTrans (qmul_congr (.eqRefl s) (shift.eqTrans inner)))).eqTrans
    ((qmul_congr (.eqRefl b) ((qmul_associative s r F).eqSymm.eqTrans (qmul_congr exactFactor (.eqRefl _)))).eqTrans
      unscaled)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartDerivativeTransport
