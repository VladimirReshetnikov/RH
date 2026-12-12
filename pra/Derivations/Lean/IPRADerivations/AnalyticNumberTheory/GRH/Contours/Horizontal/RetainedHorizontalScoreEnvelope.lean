import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalClearanceCount

/-! # Pay the original horizontal report budget from an area estimate -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalScoreEnvelope

open_ipra
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostBudget (costLimit)
open RetainedHorizontalCostFold (diskCount)
open RetainedHorizontalReportCharge (denominator lowerNumerator upperNumerator)
open RetainedHorizontalFiniteAverage (poleMass scoreMass reportLimit score_mass_split)
open RetainedHorizontalMarkSearch (findMark eligible)
open RetainedHorizontalClearanceCount (find_mark_of_scaled_score_mass)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem constant_charge_bound (B lo hi : PTm n)
    (hB : Γ ⊢[PRAAx] le B lo)
    (width : Γ ⊢[PRAAx] num 16*hi ≐ num 16*lo+B) :
    Γ ⊢[PRAAx] le (num 1700*hi+num 4*B) (num 1820*lo) :=
  Common.mul_cancel_le (by ipra_pos : Γ ⊢[PRAAx] le one (num 16)) (by ipra_le! with [hB, width])

private theorem budget_coefficient (X : PTm n) :
    Γ ⊢[PRAAx] le (num 256*(num 28*(num 3908*X))) (num 255*(num 115200*X)) := by
  ipra_le!

/-- A finite pole area bound of twenty per picked occurrence pays the
literal score threshold, with a separate bound on the number of picked
occurrences at the lower report charge. -/
theorem find_mark_of_pole_mass (q J R a c : PTm n)
    (charge : Γ ⊢[PRAAx] le (denominator q J (num 16)) (lowerNumerator q J (num 16)))
    (picked : Γ ⊢[PRAAx] le
      (denominator q J (num 16)*(diskCount J R a true+diskCount J R c false))
      (num 96*lowerNumerator q J (num 16)))
    (area : Γ ⊢[PRAAx] le (poleMass J R a c)
      (num 20*(diskCount J R a true+diskCount J R c false)*
        (succ (reportHeightDivisions R)*quadratureCount R*valueRounding R))) :
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  let N := succ (reportHeightDivisions R)
  let G := safetyDenominator R
  let Q := quadratureCount R
  let W := valueRounding R
  let B := denominator q J (num 16)
  let hi := upperNumerator q J (num 16)
  let lo := lowerNumerator q J (num 16)
  let C := diskCount J R a true+diskCount J R c false
  let V := poleMass J R a c
  let X := N*Q*W
  have width : Γ ⊢[PRAAx] num 16*hi ≐ num 16*lo+B := by
    unfold hi lo B upperNumerator denominator
    ipra_ring
  have fixed := constant_charge_bound B lo hi charge width
  have poles : Γ ⊢[PRAAx] le (B*V) (num 1920*(lo*X)) := by
    ipra_le! with [area, picked] using [B, V, C, X, N, Q, W, lo]
  have pq : Γ ⊢[PRAAx] le (G*G) Q := by
    change Γ ⊢[PRAAx] le (G*G) (W*G*G)
    ipra_le! using [W, valueRounding]
  have penalty : Γ ⊢[PRAAx] le (num 49*B*C*G*G*N*W) (num 28*(num 168*(lo*X))) := by
    ipra_le! with [Common.mul_le_mul picked pq] using [B, C, X, N, G, Q, W, lo]
  have upper : Γ ⊢[PRAAx] le (scoreMass q J R a c) (num 28*(num 3908*(lo*X))) := by
    have hsplit : Γ ⊢[PRAAx] scoreMass q J R a c ≐
        N*(num 28*((num 1700*hi+num 4*B)*Q*W+B*zero)+num 49*B*C*G*G*W)+(num 28*B)*V :=
      score_mass_split q J R a c
    ipra_le! with [hsplit, fixed, poles, penalty] using [N, G, Q, W, B, hi, C, V, X, lo]
  have cap : Γ ⊢[PRAAx] le (num 256*scoreMass q J R a c) ((num 255*N)*reportLimit q J R) := by
    ipra_le! with [upper, budget_coefficient (Γ := Γ) (lo*X)] using [reportLimit, costLimit, N, X, Q, W, lo]
  have strict := Order.mul_lt_mul_left (by ipra_pos using [N] : Γ ⊢[PRAAx] le one (num 255*N))
    (le_refl (succ (reportLimit q J R)))
  exact find_mark_of_scaled_score_mass q J R a c (lt_of_le_of_lt cap strict)

theorem find_mark_of_pole_mass_at_positive_modulus (q J R a c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (picked : Γ ⊢[PRAAx] le
      (denominator q J (num 16)*(diskCount J R a true+diskCount J R c false))
      (num 96*lowerNumerator q J (num 16)))
    (area : Γ ⊢[PRAAx] le (poleMass J R a c)
      (num 20*(diskCount J R a true+diskCount J R c false)*
        (succ (reportHeightDivisions R)*quadratureCount R*valueRounding R))) :
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  find_mark_of_pole_mass q J R a c (RetainedHorizontalReportCharge.lower_charge_at_least_one q J hq) picked area

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalScoreEnvelope
