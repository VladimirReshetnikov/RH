import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedReportEulerStage
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedPayments
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootReportScale

/-! The original report height pays the Perron side error after normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportEulerSideBudget

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open CountedGridResolutionTerm (majorantT)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_minimal)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RationalClosure (succ_le_two_pow)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedPerronMixedPayments (coefficientCap cutoffSideBudget)
open RetainedPrimePowerEulerName (shell)
open RetainedReportEulerStage (euler_observation_bound)
open RetainedRightContourValueTransfer (valueClock)
open RetainedRightScheduledEulerQuotient (observationPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] unit a ≐ unit b := congrAp2 powF h (.eqRefl two)

private theorem exponent_product {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b)) :
    Γ ⊢[PRAAx] le (x*y) (unit (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm (Common.mul_le_mul hx hy)

private theorem exponent_of_bound {x b : PTm n} (h : Γ ⊢[PRAAx] le x (unit b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b :=
  (lt_or_le b (binaryLength x)).orE (.botE _ (.impE (binary_length_minimal x b Prf.hyp0) h.wk)) Prf.hyp0

private theorem add_twenty_six_bound (x : PTm n) : Γ ⊢[PRAAx] le (x+num 26) (unit (x+num 5)) := by
  have h : Γ ⊢[PRAAx] le (x+num 26) (num 32*succ x) :=
    le_of_eq_add (d := num 31*x+num 6) (by ipra_ring)
  have c : Γ ⊢[PRAAx] le (num 32) (unit (num 5)) :=
    le_congr (.eqRefl _) (pw_numeral 2 5).eqSymm (le_refl _)
  exact le_trans h (le_congr (.eqRefl _) (unit_congr (add_comm (num 5) x))
    (exponent_product c (succ_le_two_pow x)))

private theorem height_exponent (q y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    let h := reportHT y
    Γ ⊢[PRAAx] le (reportJT q y+num 16) (unit (two*q+num 6*h+num 31)) := by
  intro h
  let A := y+h+one
  let Q := q+num 20
  let E := two*q+num 6*h+num 30
  have hQ : Γ ⊢[PRAAx] le Q (unit (q+num 5)) :=
    le_trans (le_of_eq_add (d := num 6) (by dsimp only [Q]; ipra_ring)) (add_twenty_six_bound q)
  have hA : Γ ⊢[PRAAx] le A (pw (succ h) two) := by
    have sq := (report_smoothing_guards y hy).andE₂.andE₁
    have fit : Γ ⊢[PRAAx] le A (h*h+h+one) := add_le_add_right one (add_le_add_right h sq)
    exact le_trans fit (le_congr (.eqRefl _) (Common.pw_two (succ h)).eqSymm
      (le_of_eq_add (d := h) (by ipra_ring)))
  have a : Γ ⊢[PRAAx] le A (unit (two*h)) :=
    le_trans hA (le_congr (.eqRefl _) ((pw_pow two h two).eqTrans (unit_congr (mul_comm h two)))
      (pw_le_pw two (succ_le_two_pow h)))
  have b : Γ ⊢[PRAAx] le (pw A (num 3)) (unit (num 6*h)) :=
    le_congr (.eqRefl _) ((pw_pow two (two*h) (num 3)).eqTrans (unit_congr (by ipra_ring))) (pw_le_pw (num 3) a)
  have c : Γ ⊢[PRAAx] le (pw Q two) (unit (two*q+num 10)) :=
    le_congr (.eqRefl _) ((pw_pow two (q+num 5) two).eqTrans (unit_congr (by ipra_ring))) (pw_le_pw two hQ)
  have d : Γ ⊢[PRAAx] le (pw (num 10) (num 6)) (unit (num 20)) :=
    le_congr (pw_numeral 10 6).eqSymm (pw_numeral 2 20).eqSymm
      (le_of_eq_add (d := num 48576) (by ipra_ring))
  have term : Γ ⊢[PRAAx] le (pw (num 10) (num 6)*pw Q two*pw A (num 3)) (unit E) :=
    le_congr (.eqRefl _) (unit_congr (by dsimp only [E]; ipra_ring)) (exponent_product (exponent_product d c) b)
  have small : Γ ⊢[PRAAx] le (h+num 26) (unit E) :=
    le_trans (add_twenty_six_bound h) (unit_monotone (le_of_eq_add (d := two*q+num 5*h+num 25)
      (by dsimp only [E]; ipra_ring)))
  have last : Γ ⊢[PRAAx] unit (two*q+num 6*h+num 31) ≐ unit E+unit E :=
    ((unit_congr (by dsimp only [E]; ipra_ring : Γ ⊢[PRAAx] two*q+num 6*h+num 31 ≐ E+one)).eqTrans
      ((pw_add two E one).eqTrans (congrMul (.eqRefl _) (Common.pw_one two)))).eqTrans
      (by unfold unit; ipra_ring)
  exact le_congr (by dsimp only [reportJT,h,A,Q]; ipra_ring) last.eqSymm (add_le_add₂ small term)

private theorem report_bits_bound (q y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    let h := reportHT y
    Γ ⊢[PRAAx] le (majorantBits q (reportJT q y)) (num 5*q+num 12*h+num 71) := by
  intro h
  let J := reportJT q y
  let E := two*q+num 6*h+num 31
  have H : Γ ⊢[PRAAx] le (J+num 16) (unit E) := height_exponent q y hy
  have hSq := le_congr (.eqRefl _) (pw_pow two E two) (pw_le_pw two H)
  have bound := exponent_product (exponent_product (le_refl (unit (num 9))) (succ_le_two_pow q)) hSq
  apply exponent_of_bound
  refine le_congr ?_ (unit_congr (by dsimp only [E]; ipra_ring)) bound
  have power : Γ ⊢[PRAAx] pw (J+num 16) two ≐ pw (J+num 8+num 8) two :=
    congrAp2 powF (.eqRefl two) (by ipra_ring)
  exact (congrMul (congrMul (pw_numeral 2 9) (.eqRefl _)) power).eqTrans
    (by dsimp only [majorantT]; ipra_ring)

private theorem original_band (q y : PTm n) :
    Γ ⊢[PRAAx] le (y+reportHT y) (reportJT q y+num 8) := by
  let h := reportHT y
  let J := reportJT q y
  let A := y+h+one
  let C := pw (num 10) (num 6)*pw (q+num 20) two
  have hC : Γ ⊢[PRAAx] le one C :=
    GaussianRationalHorner.positive_product _ _
      (BlockChain.one_le_pw' (Common.one_le_succ (num 9)) (num 6))
      (BlockChain.one_le_pw' (le_trans (Common.one_le_succ (num 19)) (le_add_left _ _)) two)
  have floor : Γ ⊢[PRAAx] le A J :=
    le_trans (le_base_pw (Common.one_le_succ (num 2)))
      (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw A (num 3)) hC))
        (le_add_left _ _))
  exact le_trans (le_add_right (y+h) one) (le_trans floor (le_add_right J (num 8)))

/-- The report height pays the side error for any observation within the
shared principal and nonprincipal observation bound. -/
theorem perron_side_paid_at_observation (s q y : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] le s (num 12*majorantBits q (reportJT q y)+num 51)) :
    let h := reportHT y
    let J := reportJT q y
    Γ ⊢[PRAAx] le (coefficientCap s*(cutoffSideBudget (y+h)+cutoffSideBudget y)) (num 64*(h*J)) := by
  intro h J
  let B := majorantBits q J
  let Q := q+num 20
  let A := y+h+one
  let Y := pw A (num 3)
  have hh := (report_smoothing_guards y hy).andE₁
  have hb : Γ ⊢[PRAAx] le B (num 5*q+num 12*h+num 71) := report_bits_bound q y hy
  have log : Γ ⊢[PRAAx] le (binaryLength (dyadic (shell s))) (two*(s+num 5)) :=
    exponent_of_bound (le_refl (unit (two*(s+num 5))))
  have obs : Γ ⊢[PRAAx] le (coefficientCap s) (num 7800*q+num 18720*h+num 118040) := by
    unfold coefficientCap
    ipra_le 65*sl log + 130*sl hs + 1560*sl hb
  have qh : Γ ⊢[PRAAx] le one (q*h) := GaussianRationalHorner.positive_product _ _ hq hh
  have qSmall : Γ ⊢[PRAAx] le q (q*h) :=
    le_congr (Common.mul_one_right q) (.eqRefl _) (mul_le_mul_left q hh)
  have hSmall : Γ ⊢[PRAAx] le h (q*h) :=
    le_congr (one_mul h) (.eqRefl _) (mul_le_mul_right h hq)
  have obs' : Γ ⊢[PRAAx] le (coefficientCap s) (num 150000*q*h) := by
    ipra_le sl obs + 7800*sl qSmall + 18720*sl hSmall + 118040*sl qh + 5440*sl (zero_le (q*h))
  have c1 : Γ ⊢[PRAAx] le (pw (y+h) (num 3)) Y := pw_le_pw (num 3) (le_add_right (y+h) one)
  have c0 : Γ ⊢[PRAAx] le (pw y (num 3)) Y :=
    pw_le_pw (num 3) (le_trans (le_add_right y h) (le_add_right (y+h) one))
  have c : Γ ⊢[PRAAx] le (cutoffSideBudget (y+h)+cutoffSideBudget y) (num 32*Y) := by
    change Γ ⊢[PRAAx] le (num 8*(two*pw (y+h) (num 3))+num 8*(two*pw y (num 3))) (num 32*Y)
    ipra_le 16*sl c1 + 16*sl c0
  have base : Γ ⊢[PRAAx] le (num 1000000*pw Q two*Y) J :=
    le_congr (congrMul (congrMul (pw_numeral 10 6) (.eqRefl _)) (.eqRefl _))
      (.eqRefl _) (le_add_left _ _)
  have qBound : Γ ⊢[PRAAx] le q (pw Q two) :=
    le_trans (le_add_right q (num 20)) (le_base_pw Common.one_le_two)
  have coef : Γ ⊢[PRAAx] le (num 4800000*q) (num 64000000*pw Q two) :=
    Common.mul_le_mul (le_of_eq_add (d := num 59200000) (by ipra_ring)) qBound
  have total := mul_le_mul_right (h*Y) coef
  have endCap : Γ ⊢[PRAAx] le ((num 64000000*pw Q two)*(h*Y)) (num 64*(h*J)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 64*h) base)
  exact le_trans (Common.mul_le_mul obs' c)
    (le_trans (le_congr (by ipra_ring) (.eqRefl _) total) endCap)

/-- The finite inverse-square side error of the actual nonprincipal
Perron average is at most one on the original report rectangle. -/
theorem perron_side_paid_at_report (v q y H : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hq : Γ ⊢[PRAAx] le one q)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8)) :
    let h := reportHT y
    let J := reportJT q y
    let s := observationPrecision (succ (valueClock v y h H)) q J
    Γ ⊢[PRAAx] le (coefficientCap s*(cutoffSideBudget (y+h)+cutoffSideBudget y)) (num 64*(h*J)) := by
  intro h J s
  let B := majorantBits q J
  have hs : Γ ⊢[PRAAx] le s (num 10*B+num 51) :=
    euler_observation_bound v q J y h H hq hv (original_band q y) hH
  exact perron_side_paid_at_observation s q y hy hq
    (le_trans hs (le_of_eq_add (d := two*B) (by ipra_ring)))

/-- The bare side radius used in the principal report average is at most
one. The side cap already pays an extra factor of 65. -/
theorem principal_perron_side_paid (q y : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hq : Γ ⊢[PRAAx] le one q) :
    let h := reportHT y
    let J := reportJT q y
    let s := num 12*majorantBits q J
    let X := dyadic (shell s)
    Γ ⊢[PRAAx] le (binaryLength X*(cutoffSideBudget (y+h)+cutoffSideBudget y)) (h*J) := by
  intro h J s X
  have paid := perron_side_paid_at_observation s q y hy hq
    (show Γ ⊢[PRAAx] le s (s+num 51) from le_add_right _ _)
  apply LeanProofs.IPRA.mul_le_cancel (d' := num 64)
  have weakened : Γ ⊢[PRAAx] le (num 64*(h*J)) (num 65*(h*J)) :=
    mul_le_mul_right (h*J) (le_succ_self (num 64))
  exact le_congr (by dsimp only [coefficientCap,X]; ipra_ring) (.eqRefl _) (le_trans paid weakened)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportEulerSideBudget
