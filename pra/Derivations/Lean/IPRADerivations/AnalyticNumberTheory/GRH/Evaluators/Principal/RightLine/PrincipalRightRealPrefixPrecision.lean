import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRealPrefixDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerCutoffClock

/-! An explicit precision schedule for the derivative of a fixed principal prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealPrefixPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightEulerCutoff (cutoffDerivative)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightRealPrefixDifference (real_prefix_forward)
open PrincipalRightRealWeightDifference (weightFloor)
open PrincipalTaylorCommonRowError (rawHead)
open RetainedEulerCutoffClock (cutoffClock clock_accepts_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cutoff stays fixed while the step and clocks are chosen
for the requested error. -/
theorem real_prefix_at_precision (q S tpos tneg den r e : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hden : Γ ⊢[PRAAx] le one den) :
    let X := succ r
    let W := unit (binaryLength X)
    let D := num 16*(W*W*unit e)
    let T := S*D
    let p := binaryLength (num 32*(D*D))
    let K := cutoffClock X (weightFloor p S D) p tpos tneg den
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (rawHead X q K p two one tpos tneg den)
        (rawHead X q K p (two*T+S) T tpos tneg den) D)
      (qnegative (cutoffDerivative q p K p tpos tneg den X)) one (unit e) := by
  intro X W D T p K
  let B := binaryLength X; let P := unit p
  have hW := unit_positive (Γ := Γ) B; have hU := unit_positive (Γ := Γ) e
  have hP := unit_positive (Γ := Γ) p
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (Common.one_le_succ (num 15)) (positive_product _ _ (positive_product _ _ hW hW) hU)
  have hBW : Γ ⊢[PRAAx] le B W := le_trans (le_succ_self B) (RationalClosure.succ_le_two_pow B)
  have hX : Γ ⊢[PRAAx] le X W := (binary_length_correct X).andE₁
  have hXP : Γ ⊢[PRAAx] le (num 32*(D*D)) P := (binary_length_correct _).andE₁
  have hWD : Γ ⊢[PRAAx] le W D := by
    dsimp only [D]; ipra_le 16 * 𝔞 W * (sl hW * sl hU + sl hW + sl hU) + 15 * 𝔞 W
  have eD : Γ ⊢[PRAAx] D ≐ num 16*(W*W*unit e) := .eqRefl D
  exact distance_radius_mono _ _ (num 6*(B*B)*P+num 174*(D*D)*(X*X)) (D*P) one (unit e)
    (positive_product _ _ hD hP) hU
    (by ipra_le 6 * 𝔞 P * 𝔞 (unit e) * (sl hBW * sl hBW + 2 * 𝔞 B * sl hBW) + 2 * 𝔞 W * 𝔞 W * 𝔞 P * 𝔞 (unit e) +
        174 * 𝔞 D * 𝔞 D * 𝔞 (unit e) * (sl hX * sl hX + 2 * 𝔞 X * sl hX) + 82 * 𝔞 D * 𝔞 D * 𝔞 W * 𝔞 W * 𝔞 (unit e) +
        8 * 𝔞 W * 𝔞 W * 𝔞 (unit e) * sl hXP with 𝔞 P * natEq eD)
    (real_prefix_forward q K p S D B tpos tneg den r hq hS hD hden hX (le_trans hBW hWD)
      (clock_accepts_floor X (weightFloor p S D) p tpos tneg den))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealPrefixPrecision
