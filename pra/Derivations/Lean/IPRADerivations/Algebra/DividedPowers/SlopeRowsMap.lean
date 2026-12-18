import IPRADerivations.Algebra.DividedPowers.TranslatedSlopeRows
import IPRADerivations.Algebra.DividedPowers.CurveThetaWeightsMap
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits
import IPRADerivations.Algebra.FiniteSeries.CoefficientMapComposition
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms

/-! # The slope rows under a coefficient homomorphism

The slope rows of a correction program compare, in each degree, a multiple of
`X^(p+1)` times the coefficient of the correction with a multiple of the slope
of the cleared curve times a power of `X`. Every ingredient is natural under a
coefficient homomorphism of the same modulus: the velocity coordinate of the
cleared curve (`cleared_curve_v_map`), hence the slope (`slope_body_map`), the
scalar weights, the products and the powers.

`slope_rows_map`: if the coefficients of `f` map to those of `g`, the slope
rows of `f` at the parameter `X` give the slope rows of `g` at the image of
`X`, for the image curve constants. So a slope check proved over one
presentation of the parameter ring holds over every algebra that receives it.

`slope_rows_compose`, `correction_order_compose`: the same for the composite
program, first `f` and then the homomorphism, with its order condition. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_zero select_one)
open Coefficients OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pred_le_of_lt_succ {j d : PTm n} (h : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] le (pred j) d := by
  refine le_trans ?_ (Common.le_of_lt_succ h)
  refine .orE (zero_or_succ j) ?_ ?_
  · exact le_congr ((congrPred Prf.hyp0).eqTrans pred_zero).eqSymm Prf.hyp0.eqSymm (le_refl zero)
  · exact le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_succ_self _)

/-- A map commutes with a selection by an equality test, given the images of the two
alternatives. -/
theorem map_select_eqb (φ : PTm 2) (a b A B A' B' x : PTm n)
    (hA : Γ ⊢[PRAAx] inst2 φ A x ≐ A') (hB : Γ ⊢[PRAAx] inst2 φ B x ≐ B') :
    Γ ⊢[PRAAx] inst2 φ (select (eqb a b) A B) x ≐ select (eqb a b) A' B' := by
  ipra_cases (eq_or_ne a b) as [same,diff] with [hA,hB]
  · exact (congrInst2 φ (select_one _ _ _ (eqb_of_eq same)) (.eqRefl x)).eqTrans
      (hB.eqTrans (select_one _ _ _ (eqb_of_eq same)).eqSymm)
  · exact (congrInst2 φ (select_zero _ _ _ (eqb_of_ne diff)) (.eqRefl x)).eqTrans
      (hA.eqTrans (select_zero _ _ _ (eqb_of_ne diff)).eqSymm)

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients]

/-- The velocity coordinate of the cleared curve under a coefficient homomorphism of the same
modulus. -/
theorem cleared_curve_v_map (φ : PTm 2) (p k D R S J r s x d a b c i : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (bc : Γ ⊢[PRAAx] inst2 φ b x ≐ c) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] inst2 φ (inst2 readV i (clearedCurve p k D R S a b d)) x ≐
      inst2 readV i (clearedCurve p k J r s (inst2 φ a x) c d) := by
  have lt := Common.lt_succ_of_le hi
  have src := readV_row (derivative_row_at p k D d (curveHistory (pw p k) D R S a b d) i hi)
  have dst := readV_row
    (derivative_row_at p k J d (curveHistory (pw p k) J r s (inst2 φ a x) c d) i hi)
  have v := jet_map_curve_v φ (pw p k) D R S J r s x a b c d hq hD hR hJ hr hom bc
  have ve : Γ ⊢[PRAAx] inst2 φ (inst2 readV i (curveHistory (pw p k) D R S a b d)) x ≐
      inst2 readV i (curveHistory (pw p k) J r s (inst2 φ a x) c d) :=
    ((congrInst2 φ (sequence_decode readV lt) (.eqRefl x)).eqSymm.eqTrans
      (jet_map_at φ _ _ _ _ lt).eqSymm).eqTrans
      ((entry_congr v (.eqRefl i)).eqTrans (sequence_decode readV lt))
  unfold clearedCurve
  exact (congrInst2 φ src (.eqRefl x)).eqTrans
    ((coeff_map_scale_of_hom φ _ D R S _ J r s x _ _ hq hD hR hq hJ hr hom).eqTrans
      ((scalar_right_congr _ _ _ ve).eqTrans dst.eqSymm))

/-- The slope of the cleared curve under a coefficient homomorphism of the same modulus. -/
theorem slope_body_map (φ : PTm 2) (p k D R S J r s x d a h j : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] inst2 φ (inst2 slopeBody j (slopeData p k D R S d a h)) x ≐
      inst2 slopeBody j (slopeData p k J r s d (inst2 φ a x) (inst2 φ h x)) := by
  refine (congrInst2 φ (slope_coefficient p k D R S d a h j) (.eqRefl x)).eqTrans
    (Prf.eqTrans ?_ (slope_coefficient p k J r s d (inst2 φ a x) (inst2 φ h x) j).eqSymm)
  refine (coeff_map_add φ _ D R S _ J r s x _ _ hom).eqTrans (sum_congr _ _ ?_ ?_)
  · refine map_select_eqb φ _ _ _ _ _ _ x ?_ hom.andE₁
    exact (coeff_map_scale_of_hom φ _ D R S _ J r s x _ _ hq hD hR hq hJ hr hom).eqTrans
      (scalar_right_congr _ _ _ (cleared_curve_v_map φ p k D R S J r s x d a _ _ (pred j)
        hq hD hR hJ hr hom hom.andE₁ (pred_le_of_lt_succ hj)))
  · exact map_select_eqb φ _ _ _ _ _ _ x hom.andE₁
      (coeff_map_scale_of_hom φ _ D R S _ J r s x _ _ hq hD hR hq hJ hr hom)

/-- The slope rows of a correction program pass along a coefficient homomorphism of the same
modulus to the program of the image coefficients, at an element equal to the image of the
parameter and for the image curve constants. -/
theorem slope_rows_map_at (φ f g : PTm 2) (p k D R S J r s x X X' d a h m u w : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (hX : Γ ⊢[PRAAx] inst2 φ X x ≐ X')
    (prog : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
      inst2 φ (inst2 f (var 0) (Syn.shift u)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift w)))
    (rows : Γ ⊢[PRAAx] slopeRows f p k D R S X d a h m u) :
    Γ ⊢[PRAAx] slopeRows g p k J r s X' d (inst2 φ a x) (inst2 φ h x) m w := by
  unfold slopeRows slopeRowTest at rows ⊢
  ipra_enter [hj] with [hq,hD,hR,hJ,hr,hom,hX] using [subst_coeffScale,subst_coeffMul,
    subst_coeffPower,subst_slopeData,subst_inst2,subst_coeffHom,pw]
  have row := rows.allOpen.wk.impE hj
  simp only [Syn.shift,subst_coeffPower,subst_slopeData,subst_pairT,pw,subst_ap2,PTm.subst_add,
    PTm.subst_succ,one,PTm.subst_zero] at row
  exact ((coeff_map_scale_of_hom φ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hq hJ hr hom).eqTrans
      (scalar_right_congr _ _ _ ((coeff_map_mul φ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
        (mul_pair_congr _ _ _ _ ((coeff_map_power φ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
            (coeff_power_congr _ _ _ _ hX (.eqRefl _)))
          (prog.allOpen.wk.impE hj))))).eqSymm.eqTrans
    ((congrInst2 φ row (.eqRefl _)).eqTrans
      ((coeff_map_scale_of_hom φ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hq hJ hr hom).eqTrans
        (scalar_right_congr _ _ _ ((coeff_map_mul φ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
          (mul_pair_congr _ _ _ _
            (slope_body_map φ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr hom hj)
            ((coeff_map_power φ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
              (coeff_power_congr _ _ _ _ hX (.eqRefl _))))))))

/-- The slope rows of a correction program pass along a coefficient homomorphism of the same
modulus to the program of the image coefficients, at the image parameter and for the image curve
constants. -/
theorem slope_rows_map (φ f g : PTm 2) (p k D R S J r s x X d a h m u w : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (prog : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
      inst2 φ (inst2 f (var 0) (Syn.shift u)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift w)))
    (rows : Γ ⊢[PRAAx] slopeRows f p k D R S X d a h m u) :
    Γ ⊢[PRAAx] slopeRows g p k J r s (inst2 φ X x) d (inst2 φ a x) (inst2 φ h x) m w :=
  slope_rows_map_at φ f g p k D R S J r s x X _ d a h m u w hq hD hR hJ hr hom (.eqRefl _) prog rows

/-- The slope rows for the composite program: first `f`, then the homomorphism. -/
theorem slope_rows_compose (φ f : PTm 2) (p k D R S J r s x X X' d a h m u : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (hX : Γ ⊢[PRAAx] inst2 φ X x ≐ X')
    (rows : Γ ⊢[PRAAx] slopeRows f p k D R S X d a h m u) :
    Γ ⊢[PRAAx] slopeRows (composeBody f φ) p k J r s X' d (inst2 φ a x) (inst2 φ h x) m
      (pairT u x) := by
  refine slope_rows_map_at φ f (composeBody f φ) p k D R S J r s x X X' d a h m u (pairT u x)
    hq hD hR hJ hr hom hX ?_ rows
  ipra_enter [_hj] using [subst_inst2,subst_pairT]
  exact (compose_body f φ _ _ _).eqSymm

omit [ModularCoefficients] [UnitalCoefficients] in
/-- The composite program has its first two outputs zero if `f` has. -/
theorem correction_order_compose (φ f : PTm 2) (q D R S p I r s x u : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ q D R S p I r s x)
    (low : Γ ⊢[PRAAx] correctionOrder f q D u) :
    Γ ⊢[PRAAx] correctionOrder (composeBody f φ) p I (pairT u x) := by
  unfold correctionOrder at low ⊢
  simp only [Syn.shift,two,one,PTm.subst_succ,PTm.subst_zero] at low
  ipra_enter [hj] with [hom] using [subst_coeffHom,subst_inst2,subst_pairT,subst_coeffZero]
  exact (compose_body f φ _ _ _).eqTrans
    ((congrInst2 φ (low.allOpen.wk.impE hj) (.eqRefl _)).eqTrans hom.andE₁)

#print axioms map_select_eqb
#print axioms cleared_curve_v_map
#print axioms slope_body_map
#print axioms slope_rows_map_at
#print axioms slope_rows_map
#print axioms slope_rows_compose
#print axioms correction_order_compose

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
