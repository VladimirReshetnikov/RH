import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedLowOrdinateBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalUniformCollar

/-! The low-ordinate polynomial radius is larger even than the exact
previous all-ordinate radius, uniformly over the original report inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateGain

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open RetainedEulerCenterReadback (lipschitz squareCap stepDenFor)
open RetainedOffAxisReportCollar (doubledChart)
open QuarticTaylorCoefficientProgram (anchor)
open OneSidedReportScaleTerms (reportJT reportHT)
open RetainedAxisReportPrecision (size)
open RetainedTaylorDegreeBudget (outerNumerator magnitude radius_numerators)
open RetainedOriginalUniformCollar (widthDenominatorFor compactDenominator)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sq (x : PTm n) : Γ ⊢[PRAAx] pw x two ≐ x*x :=
  (pw_succ x one).eqTrans (congrMul (pw_one x) (.eqRefl x))

private theorem unite {a b c : PTm n} (h : Γ ⊢[PRAAx] a+b ≐ c) : Γ ⊢[PRAAx] unit a*unit b ≐ unit c :=
  (pw_add two _ _).eqSymm.eqTrans (congrAp2 powF h (.eqRefl _))

private theorem unitPow {a b c : PTm n} (h : Γ ⊢[PRAAx] a*b ≐ c) : Γ ⊢[PRAAx] pw (unit a) b ≐ unit c :=
  (pw_pow two _ _).eqTrans (congrAp2 powF h (.eqRefl _))

theorem anchor_modulus (q y : PTm n) :
    Γ ⊢[PRAAx] le (unit (num 58)*succ q) (anchor (reportJT q y)) := by
  let V := succ q
  let W := q+num 20
  let J := reportJT q y
  have f : Γ ⊢[PRAAx] le (unit (num 18)) (pw (num 10) (num 6)) :=
    le_congr (unitPow (by ipra_ring : Γ ⊢[PRAAx] num 3*num 6 ≐ num 18)) (.eqRefl _)
      (pw_le_pw _ (le_congr (pw_numeral 2 3).eqSymm (.eqRefl _) (le_of_eq_add (d := two) (by ipra_ring))))
  have w : Γ ⊢[PRAAx] le (unit (num 4)) W :=
    le_congr (pw_numeral 2 4).eqSymm (.eqRefl _) (le_of_eq_add (d := q+num 4) (by dsimp only [W]; ipra_ring))
  have base : Γ ⊢[PRAAx] le (pw (num 10) (num 6)*pw W two) (J+num 12) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (pw_one_le (Γ := Γ) (le_add_left one (y+reportHT y)) (num 3))))
      (le_trans (le_add_left _ _) (le_add_right J (num 12)))
  have j₀ := le_trans (le_congr (unite (by ipra_ring : Γ ⊢[PRAAx] num 18+num 8 ≐ num 26)) (.eqRefl _)
    (Common.mul_le_mul f (le_congr (unite (by ipra_ring : Γ ⊢[PRAAx] num 4+num 4 ≐ num 8)) (sq W).eqSymm (Common.mul_le_mul w w)))) base
  have j₁ := le_trans (le_congr ((mul_assoc _ _ _).eqSymm.eqTrans
    (congrMul (unite (by ipra_ring : Γ ⊢[PRAAx] num 18+num 4 ≐ num 22)) (.eqRefl V))) (.eqRefl _)
    (Common.mul_le_mul f (le_congr (.eqRefl _) (sq W).eqSymm
      (Common.mul_le_mul w (le_of_eq_add (d := num 19) (by dsimp only [W,V]; ipra_ring)))))) base
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] unit (num 10)*(unit (num 26)*(unit (num 22)*V)) ≐
    ((unit (num 10)*unit (num 26))*unit (num 22))*V).eqTrans
    (congrMul ((congrMul (unite (by ipra_ring : Γ ⊢[PRAAx] num 10+num 26 ≐ num 36)) (.eqRefl _)).eqTrans
      (unite (by ipra_ring : Γ ⊢[PRAAx] num 36+num 22 ≐ num 58))) (.eqRefl _))) (.eqRefl _)
    (mul_le_mul_left (unit (num 10)) (le_congr (.eqRefl _) (sq _).eqSymm (Common.mul_le_mul j₀ j₁)))

private theorem size_by_anchor (q J : PTm n) :
    Γ ⊢[PRAAx] le (size q J) (two*succ q*anchor J) := by
  let V := succ q
  have bound := mul_le_mul_left (two*(num 256*V))
    (le_congr (.eqRefl _) ((pw_mul_bases (Γ := Γ) two (J+num 12) two).eqTrans (congrMul (pw_numeral 2 2) (.eqRefl _)))
      (pw_le_pw two (by ipra_le sl (zero_le J) + 8*sl (zero_le one) : Γ ⊢[PRAAx] le (J+num 8+num 8) (two*(J+num 12)))))
  exact le_congr (by unfold size CountedGridResolutionTerm.majorantT; dsimp only [V]; ipra_ring)
    ((by ipra_ring : Γ ⊢[PRAAx] (two*(num 256*V))*(num 4*pw (J+num 12) two) ≐ two*V*(num 1024*pw (J+num 12) two)).eqTrans
      (congrMul (.eqRefl _) (congrMul (pw_numeral 2 10) (.eqRefl _))).eqSymm) bound

private theorem variation_power (q J : PTm n) : Γ ⊢[PRAAx] le (pw (anchor J) (num 5)) (lipschitz q J) := by
  let A := anchor J
  have hi : Γ ⊢[PRAAx] le (succ A) (num 128*A) := by
    ipra_le sl (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J) + 126*sl (zero_le A)
  have r := Order.le_of_lt_succ (le_congr (.eqRefl _)
    ((congrMul (pw_numeral 2 7).eqSymm (.eqRefl A)).eqTrans (radius_numerators J).andE₂.andE₂) hi)
  have m : Γ ⊢[PRAAx] le (pw A two) (magnitude q J) := le_trans (pw_le_pw two (le_succ_self A))
    (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right _ (positive_product _ _ (unit_positive (Γ := Γ) (num 11)) (Common.one_le_succ q))))
  have hull : Γ ⊢[PRAAx] pw A (num 5) ≐ pw A two*A*A*A :=
    (pw_succ A (num 4)).eqTrans (congrMul ((pw_succ A (num 3)).eqTrans (congrMul (pw_succ A two) (.eqRefl _))) (.eqRefl _))
  exact le_trans (le_congr hull.eqSymm (.eqRefl _) (Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul m r) r) r))
    (le_trans (le_add_right _ _) (le_add_left _ one))

private theorem width_power (q J : PTm n) : Γ ⊢[PRAAx] le (pw (lipschitz q J) (num 4)) (widthDenominatorFor true q J) := by
  let L := lipschitz q J
  let K := pw (num 6*L) (num 4)
  let D := stepDenFor true q J (doubledChart J)
  have bound : Γ ⊢[PRAAx] le K (num 128*K*(squareCap q (doubledChart J)*two)) := le_trans
    (le_congr (one_mul K) (.eqRefl _) (mul_le_mul_right K (Common.one_le_succ (num 127))))
    (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (positive_product _ _ (le_trans Common.one_le_two (le_add_right two _)) Common.one_le_two)))
  exact le_trans (pw_le_pw (num 4) (le_congr (one_mul L) (.eqRefl _) (mul_le_mul_right L (Common.one_le_succ (num 5)))))
    (le_trans bound (le_trans (le_succ_self _)
      (le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D (Common.one_le_succ (num 3))))
        (le_trans (maximum_right (num 4*compactDenominator q J) (num 4*D)) (maximum_right _ _)))))

/-- Even the published sufficient polynomial for the low-ordinate
strip improves the previous exact uniform width by a factor of 2048
at every original modulus and height. -/
theorem gain (q y : PTm n) :
    let J := reportJT q y
    let U := size q J
    let P := (unit (num 854)*pw (succ q) (num 10))*pw U (num 5)
    Γ ⊢[PRAAx] le (unit (num 11)*P) (widthDenominatorFor true q J) := by
  intro J U P
  let A := anchor J
  let V := succ q
  have coeff : Γ ⊢[PRAAx] unit (num 11)*(unit (num 854)*unit (num 5)) ≐ unit (num 870) :=
    (congrMul (.eqRefl _) (pw_add two _ _).eqSymm).eqTrans (unite (by ipra_ring))
  have raw := mul_le_mul_left (unit (num 11)) (mul_le_mul_left (unit (num 854)*pw V (num 10))
    (le_congr (.eqRefl _) ((pw_mul_bases _ _ _).eqTrans (congrMul (pw_mul_bases _ _ _) (.eqRefl _)))
      (pw_le_pw (num 5) (size_by_anchor (Γ := Γ) q J))))
  have combo := le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] unit (num 11)*((unit (num 854)*pw V (num 10))*
      ((unit (num 5)*pw V (num 5))*pw A (num 5))) ≐
      ((unit (num 11)*(unit (num 854)*unit (num 5)))*(pw V (num 10)*pw V (num 5)))*pw A (num 5)).eqTrans
      (congrMul (congrMul coeff ((pw_add V (num 10) (num 5)).eqSymm.eqTrans
        (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 10+num 5 ≐ num 15) (.eqRefl _)))) (.eqRefl _))) raw
  have trim := mul_le_mul_right (pw A (num 5)) (le_congr
    ((pw_mul_bases (Γ := Γ) (unit (num 58)) V (num 15)).eqTrans
      (congrMul (unitPow (by ipra_ring : Γ ⊢[PRAAx] num 58*num 15 ≐ num 870)) (.eqRefl _)))
    (.eqRefl _) (pw_le_pw (num 15) (anchor_modulus (Γ := Γ) q y)))
  exact le_trans combo (le_trans (le_congr (.eqRefl _)
    (((pw_add A (num 15) (num 5)).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 15+num 5 ≐ num 5*num 4) (.eqRefl _))).eqTrans
      (pw_pow A (num 5) (num 4)).eqSymm) trim)
    (le_trans (pw_le_pw (num 4) (variation_power q J)) (width_power q J)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateGain
