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
  have spec : Γ ⊢[PRAAx] le (pw R e) (Y*pw P e) := (ceiling_eighth_enclosure k y (by ipra_pos [hy])).andE₁
  have sqrt : Γ ⊢[PRAAx] le y (pw A two) :=
    le_congr (.eqRefl _) (Common.pw_two A).eqSymm (by ipra_le! with [lt_isqrt_succ_sq (Γ := Γ) y] using [A])
  have fourth : Γ ⊢[PRAAx] le (pw y (num 4)) (pw A e) :=
    le_congr (.eqRefl _) ((pw_pow A two (num 4)).eqTrans (congrAp2 powF (by dsimp only [e]; ipra_ring) (.eqRefl A)))
      (pw_le_pw (num 4) sqrt)
  have ratio : Γ ⊢[PRAAx] le (pw (num 5) e) (pw (num 3) e*y) :=
    le_congr (pw_numeral 5 8).eqSymm (congrMul (pw_numeral 3 8).eqSymm (.eqRefl y))
      (by ipra_le! with [mul_le_mul_left (num 6561) hy] : Γ ⊢[PRAAx] le (num 390625) (num 6561*y))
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
  have hyU : Γ ⊢[PRAAx] le y U := (report_dyadic_guards n₀ y hy hyn).andE₂.andE₁
  have hA : Γ ⊢[PRAAx] le (num 8) A :=
    le_trans (Isqrt.le_of_sq_le (t := num 8) (by ipra_le! with [hy])) (le_succ_self (isqrt y))
  have right : Γ ⊢[PRAAx] le (num 15*y) (A*P) := by
    have eq : Γ ⊢[PRAAx] (two*A)*U ≐ A*P :=
      (by ipra_ring : Γ ⊢[PRAAx] (two*A)*U ≐ A*(U*two)).eqTrans (congrMul (.eqRefl _) (pw_succ two T).eqSymm)
    ipra_le! with [hyU, mul_le_mul_right U (by ipra_le! with [hA] : Γ ⊢[PRAAx] le (num 15) (two*A)), eq]
  exact Common.mul_cancel_le (c := num 5) (by ipra_pos)
    (by ipra_le! with [report_left_power_head k y hy, right] using [ceilingNumerator, A, P])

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
  let D := chargeDenominator*weightDenominator J
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos [(report_dyadic_guards n₀ y hy hyn).andE₁] using [B, A]
  have amp : Γ ⊢[PRAAx] le (num 3*ceilingNumerator k y) (two*(A*P)) := report_left_amplitude_paid n₀ y hy hyn
  have harm : Γ ⊢[PRAAx] le (num 352*M) (num 3649*D*(T*T)) :=
    harmonic_budget_at_report_clock q n₀ y J hn₀ hy hyn hq hqn
  have main : Γ ⊢[PRAAx] le (num 1056*L) (num 33629184*B*E) := by
    refine le_congr ?_ ?_ (mul_le_mul_left (num 4608) (Common.mul_le_mul amp harm))
    · dsimp only [L]
      ipra_ring
    · dsimp only [B, D, E, P]
      ipra_ring
  exact Common.mul_cancel_le (c := num 1056) (by ipra_pos)
    (by ipra_le! with [main, mul_le_mul_right E hB] using [B, A, T, k, E, L, M])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportContourSideBudget
