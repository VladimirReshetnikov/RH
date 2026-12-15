import IPRADerivations.Algebra.DividedPowers.TranslatedCubic
import IPRADerivations.Algebra.FiniteSeries.TaylorLinearQuadratic
import IPRADerivations.Algebra.FiniteSeries.DegreeClassProduct

/-! # High slopes of the translated curve

The quadratic correction drops out above degree two. The velocity
recurrence moves the index down twice, translating the class p+1
to p−1. Keep the rescaling element X arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_zero select_one)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def slopeData (p k F R S d a h : PTm n) :=
  let q := pw p k
  linearQuadraticData q F (clearedCurve p k F R S a (coeffZero q F) d)
    (p * pred q) (coeffScale q F (p * two) h)
omit [Coefficients] in
ipra_subst slopeData [pw,subst_linearQuadraticData,subst_clearedCurve,subst_coeffZero,subst_coeffScale]

def slopeBody : PTm 2 := linearQuadraticBody readV

theorem slope_coefficient (p k F R S d a h j : PTm n) :
    let q := pw p k
    let C := clearedCurve p k F R S a (coeffZero q F) d
    Γ ⊢[PRAAx] inst2 slopeBody j (slopeData p k F R S d a h) ≐
      coeffAdd q F (select (eqb j zero) (coeffScale q F (p * pred q) (inst2 readV (pred j) C))
        (coeffZero q F)) (select (eqb j two) (coeffZero q F) (coeffScale q F (p * two) h)) :=
  linear_quadratic_at _ _ _ _ _ _ _

def translatedSlopeTarget (q p D R S X m y j : PTm n) :=
  coeffScale q D (inst2 degreeClassWeight j (pairT m (succ p)))
    (coeffMul q D R S (inst2 slopeBody j y) (coeffPower q D R S X j))
omit [Coefficients] in
ipra_subst translatedSlopeTarget [subst_coeffScale,subst_inst2,subst_coeffMul,subst_coeffPower]

variable [ModularCoefficients]

theorem slope_initial (p k D R S d a h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] inst2 slopeBody j (slopeData p k D R S d a h) ≐ coeffZero (pw p k) D := by
  have init := readV_row (cleared_curve_initial p k D R S a (coeffZero (pw p k) D) d hp hq hD hR)
  refine (slope_coefficient p k D R S d a h j).eqTrans ?_
  refine (sum_congr _ _ ?_ (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hj)))).eqTrans
    (empty_add_empty _ _)
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hj)) as [lo,lin] with [init]
  · exact select_one _ _ _ (eqb_of_eq (le_antisymm (Common.le_of_lt_succ lo) (zero_le _)))
  · have ne := Common.ne_of_lt (lt_congr (.eqRefl zero) lin.eqSymm (le_refl one))
    refine (select_zero _ _ _ (eqb_of_ne (Order.ne_symm ne))).eqTrans ?_
    have prev := (congrPred lin).eqTrans (pred_succ zero)
    exact (scalar_right_congr _ _ _
      ((congrInst2 readV prev (.eqRefl _)).eqTrans init)).eqTrans (scalar_zero_vec _ _ _)

#print axioms slope_initial

theorem translated_slope_target_zero (p d D R S X a h m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (hj : Γ ⊢[PRAAx] lt j two) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] translatedSlopeTarget q p D R S X m (slopeData p (d+d) D R S d a h) j ≐ coeffZero q D := by
  have z := slope_initial p (d+d) D R S d a h j hp hq hD hR hj
  refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ z (.eqRefl _))).eqTrans ?_
  exact (scalar_right_congr _ _ _ (empty_left_product _ _ _ _ _)).eqTrans (scalar_zero_vec _ _ _)

omit [ModularCoefficients] in
theorem translated_slope_target_reduced (q p D R S X m y j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q D one (translatedSlopeTarget q p D R S X m y j) ≐ translatedSlopeTarget q p D R S X m y j := by
  unfold translatedSlopeTarget
  ipra_rw [scale_mul _ _ _ _ _ hq,one_mul] using [subst_coeffScale]

#print axioms translated_slope_target_zero
#print axioms translated_slope_target_reduced

private theorem cleared_v_step (p k D R S d a i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hi : Γ ⊢[PRAAx] le one i) (hd : Γ ⊢[PRAAx] lt i d) :
    let q := pw p k
    let C := clearedCurve p k D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] coeffScale q D (succ i) (inst2 readV (succ i) C) ≐
      coeffScale q D p (entry (translatedX p k D R S d a) i) := by
  intro q C
  let b := coeffZero q D
  have pos := le_trans Common.one_le_two hq
  have step := cleared_curve_step p k D R S a b d i hp hq hD hR (scalar_zero_vec _ _ _) hd
  have vanish := (congrInst2 constantBody (Common.pos_of_one_le hi) (.eqRefl (constantData q D b))).eqTrans
    (constant_succ _ _ _ _)
  refine ((snd_pair _ _).fstE.eqSymm.eqTrans step.sndE.fstE).eqTrans ?_
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ ((scalar_right_congr _ _ _ vanish).eqTrans (scalar_zero_vec _ _ _)) (.eqRefl _)).eqTrans ?_
  exact (zero_scalar _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ (sequence_decode readX (lt_of_lt_of_le hd (le_succ_self _))).eqSymm)

theorem slope_coefficient_high (p k D R S d a h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hj : Γ ⊢[PRAAx] lt two j) (hd : Γ ⊢[PRAAx] le j d) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q D (p * pred j) (inst2 slopeBody j (slopeData p k D R S d a h)) ≐
      coeffScale q D (pred q * pw p (succ two)) (entry (translatedX p k D R S d a) (monus j two)) := by
  intro q
  let i := monus j two
  let C := clearedCurve p k D R S a (coeffZero q D) d
  have pos := le_trans Common.one_le_two hq
  have index : Γ ⊢[PRAAx] j ≐ succ (succ i) :=
    (eq_add_of_le (le_of_lt hj)).eqTrans (by dsimp only [i]; ipra_ring)
  have prev := (congrPred index).eqTrans (pred_succ _)
  have live := le_trans (le_succ_self (succ i)) (le_congr index (.eqRefl _) hd)
  have step := cleared_v_step p k D R S d a i hp hq hD hR (Common.one_le_monus_of_lt _ _ hj) live
  have high : Γ ⊢[PRAAx] inst2 slopeBody j (slopeData p k D R S d a h) ≐
      coeffScale q D (p * pred q) (inst2 readV (succ i) C) := by
    have hj₀ : Γ ⊢[PRAAx] lt zero j := lt_of_le_of_lt (zero_le _) hj
    refine (slope_coefficient _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ (select_zero _ _ _ (eqb_of_ne (Order.ne_symm (Common.ne_of_lt hj₀))))
      (select_zero _ _ _ (eqb_of_ne (Order.ne_symm (Common.ne_of_lt hj))))).eqTrans ?_
    refine (add_comm_vec _ _ _ _).eqTrans ((zero_scalar _ _ _ _ pos).eqTrans ?_)
    exact scalar_right_congr _ _ _ (congrInst2 readV prev (.eqRefl _))
  have left : Γ ⊢[PRAAx] p * pred j * (p * pred q) ≐ (pred q * (p * p)) * succ i := by
    ipra_rw [prev]
    ipra_ring
  have right : Γ ⊢[PRAAx] pred q * (p * p) * p ≐ pred q * pw p (succ two) := by
    ipra_rw [pw_succ,Common.pw_two]
    ipra_ring
  refine (scalar_right_congr _ _ _ high).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [left] using [subst_coeffScale]
  refine (scale_mul _ _ _ _ _ pos).eqSymm.eqTrans ((scalar_right_congr _ _ _ step).eqTrans ?_)
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  ipra_rw [right] using [subst_coeffScale]

theorem slope_target_high (p k D I R S Z d a h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (hj : Γ ⊢[PRAAx] lt two j) (hd : Γ ⊢[PRAAx] le j d) :
    let q := pw p k
    let X := coeffPower q D R S Z j
    let A := congruencePart q D (succ d) I (pred p) (translatedX p k D R S d a)
    Γ ⊢[PRAAx] coeffScale q D (p * pred j) (translatedSlopeTarget q p D R S Z I (slopeData p k D R S d a h) j) ≐
      coeffScale q D (pred q) (coeffScale q D (pw p (succ two))
        (coeffMul q D R S X (entry A (monus j two)))) := by
  intro q X A
  have pos := le_trans Common.one_le_two hq
  have row := slope_coefficient_high p k D R S d a h j hp hq hD hR hj hd
  have index := (eq_add_of_le (le_of_lt hj)).eqTrans (add_comm _ _)
  have shift : Γ ⊢[PRAAx] succ p ≐ pred p + two :=
    (congrSucc (prime_eq_succ_pred hp)).eqTrans (by ipra_ring)
  have live := Common.lt_succ_of_le (le_trans (Common.monus_le_self j two) hd)
  exact (degree_class_product_transfer q D R S (succ d) I (monus j two) (pred p) two j
    (succ p) X _ _ _ _ pos hD hI live index shift row).eqTrans (scale_mul _ _ _ _ _ pos).eqSymm

#print axioms slope_coefficient
#print axioms slope_coefficient_high
#print axioms slope_target_high

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
