import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPowerAmplitude
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportHarmonicBudget
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared

/-! The left amplitude and the normalized side allowance at the original report scale. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportContourSideBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootReportScale (report_dyadic_guards)
open RetainedLeftBinWeights (weightDenominator)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftPowerAmplitude (ceilingNumerator ceiling_eighth_enclosure)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedReportHarmonicBudget (harmonic_budget_at_report_clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem report_left_power_head (k y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    Γ ⊢[PRAAx] le (num 5*(y*rootWeight k (num 5) (num 8) y)) (num 3*(succ (isqrt y)*unit k)) := by
  let R := y*rootWeight k (num 5) (num 8) y
  let A := succ (isqrt y)
  let P := unit k
  let e : PTm n := num 8
  let Y := pw y (num 3)
  have hy₁ := le_trans (Common.one_le_succ (Γ := Γ) (num 99)) hy
  have spec : Γ ⊢[PRAAx] le (pw R e) (Y*pw P e) := (ceiling_eighth_enclosure k y hy₁).andE₁
  have sqrt : Γ ⊢[PRAAx] le y (pw A two) := by
    have eq := congrMul (succ_eq_add_one (Γ := Γ) (isqrt y)).eqSymm (succ_eq_add_one (isqrt y)).eqSymm
    exact le_congr (.eqRefl _) (eq.eqTrans (Common.pw_two A).eqSymm) (le_of_lt (lt_isqrt_succ_sq y))
  have fourth : Γ ⊢[PRAAx] le (pw y (num 4)) (pw A e) :=
    le_congr (.eqRefl _) ((pw_pow A two (num 4)).eqTrans (congrAp2 powF (by dsimp only [e]; ipra_ring) (.eqRefl A)))
      (pw_le_pw (num 4) sqrt)
  have ratio : Γ ⊢[PRAAx] le (pw (num 5) e) (pw (num 3) e*y) := by
    refine le_congr (pw_numeral 5 8).eqSymm (congrMul (pw_numeral 3 8).eqSymm (.eqRefl y)) ?_
    exact le_trans (le_of_eq_add (d := num 265475) (by ipra_ring)) (mul_le_mul_left (num 6561) hy)
  have expand : Γ ⊢[PRAAx] Y*y ≐ pw y (num 4) :=
    (congrMul (.eqRefl Y) (Common.pw_one y).eqSymm).eqTrans
      ((pw_add y (num 3) one).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl y)))
  have gain : Γ ⊢[PRAAx] le (pw (num 5) e*Y) (pw (num 3) e*pw A e) :=
    le_trans
      (le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] (pw (num 3) e*y)*Y ≐ pw (num 3) e*(Y*y)).eqTrans
        (congrMul (.eqRefl _) expand)) (mul_le_mul_right Y ratio))
      (mul_le_mul_left (pw (num 3) e) fourth)
  have powers : Γ ⊢[PRAAx] le (pw (num 5*R) e) (pw (num 3*(A*P)) e) :=
    le_congr (pw_mul_bases _ _ _).eqSymm
      ((pw_mul_bases _ _ _).eqTrans ((congrMul (.eqRefl _) (pw_mul_bases _ _ _)).eqTrans (by ipra_ring))).eqSymm
      (le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (pw (num 5) e) spec))
        (mul_le_mul_right (pw P e) gain))
  exact PowerCleared.pw_le_cancel (k := num 7) powers

/-- At one more dyadic digit than the report length, the upward
three-eighths amplitude enclosure uses at most two thirds of the rounded
square-root scale. -/
theorem report_left_amplitude_paid (n₀ y : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀)) :
    let k := succ (reportLT n₀)
    Γ ⊢[PRAAx] le (num 3*ceilingNumerator k y) (two*(succ (isqrt y)*unit k)) := by
  intro k
  let T := reportLT n₀
  let U := unit T
  let P := unit k
  let A := succ (isqrt y)
  let R := y*rootWeight k (num 5) (num 8) y
  let C := ceilingNumerator k y
  have hyU : Γ ⊢[PRAAx] le y U := (report_dyadic_guards n₀ y hy hyn).andE₂.andE₁
  have hA : Γ ⊢[PRAAx] le (num 8) A :=
    le_trans (Isqrt.le_of_sq_le (t := num 8) (le_trans
      (le_of_eq_add (d := num 36) (by ipra_ring)) hy)) (le_succ_self (isqrt y))
  have right : Γ ⊢[PRAAx] le (num 15*y) (A*P) := by
    have extra : Γ ⊢[PRAAx] le (num 15) (two*A) :=
      le_trans (le_of_eq_add (d := one) (by ipra_ring)) (mul_le_mul_left two hA)
    have eq : Γ ⊢[PRAAx] (two*A)*U ≐ A*P :=
      (by ipra_ring : Γ ⊢[PRAAx] (two*A)*U ≐ A*(U*two)).eqTrans
        (congrMul (.eqRefl _) (pw_succ two T).eqSymm)
    exact le_trans (mul_le_mul_left (num 15) hyU)
      (le_congr (.eqRefl _) eq (mul_le_mul_right U extra))
  have round : Γ ⊢[PRAAx] C ≐ R+y :=
    (congrMul (.eqRefl y) (succ_eq_add_one _)).eqTrans (by dsimp only [R]; ipra_ring)
  have head : Γ ⊢[PRAAx] le (num 3*(num 5*R)) (num 3*(num 3*(A*P))) :=
    mul_le_mul_left (num 3) (report_left_power_head k y hy)
  have total : Γ ⊢[PRAAx] le (num 15*C) (num 10*(A*P)) :=
    le_congr ((congrMul (.eqRefl _) round).eqTrans (by ipra_ring)).eqSymm (by ipra_ring)
      (add_le_add₂ head right)
  change Γ ⊢[PRAAx] le (num 3*C) (two*(A*P))
  exact Common.mul_cancel_le (c := num 5) (Common.one_le_succ (num 4))
    (le_congr (by ipra_ring) (by ipra_ring) total)

/-- Pay the normalized left and horizontal sides at the actual report
scale with an integer radius. -/
theorem report_contour_side_paid (q n₀ y J : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q)
    (hqn : Γ ⊢[PRAAx] le q n₀) :
    let T := reportLT n₀
    let k := succ T
    let M := weightedChargeMass chargeBody J (reportHT y) q
    let E := chargeDenominator*(unit k*weightDenominator J)
    let L := ceilingNumerator k y*(num 2304*(M+M))
    Γ ⊢[PRAAx] le (E+L) ((num 5310*(succ (isqrt y)*(T*T)))*(num 6*E)) := by
  intro T k M E L
  let P := unit k
  let A := succ (isqrt y)
  let B := A*(T*T)
  let C := ceilingNumerator k y
  let D := chargeDenominator*weightDenominator J
  have hT := (report_dyadic_guards n₀ y hy hyn).andE₁
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ (Common.one_le_succ (isqrt y))
    (Common.one_le_mul _ _ hT hT)
  have amp : Γ ⊢[PRAAx] le (num 3*C) (two*(A*P)) := report_left_amplitude_paid n₀ y hy hyn
  have harm : Γ ⊢[PRAAx] le (num 352*M) (num 3649*D*(T*T)) :=
    harmonic_budget_at_report_clock q n₀ y J hn₀ hy hyn hq hqn
  have main : Γ ⊢[PRAAx] le (num 1056*L) (num 33629184*B*E) :=
    le_congr (by dsimp only [L,C]; ipra_ring) (by dsimp only [B,D,E,P]; ipra_ring)
      (mul_le_mul_left (num 4608) (Common.mul_le_mul amp harm))
  have room : Γ ⊢[PRAAx] le (num 1056*E) (num 14976*B*E) :=
    mul_le_mul_right E (le_trans (le_of_eq_add (d := num 13920) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hB)))
  change Γ ⊢[PRAAx] le (E+L) ((num 5310*B)*(num 6*E))
  exact Common.mul_cancel_le (c := num 1056) (Common.one_le_succ (num 1055))
    (le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ room main))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportContourSideBudget
