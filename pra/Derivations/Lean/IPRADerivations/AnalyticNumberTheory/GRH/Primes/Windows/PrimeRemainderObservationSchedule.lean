import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecaySchedule

/-! Pay both signed observation errors before selecting the geometric grid. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderObservationSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPowerDifference (budget)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderObservedEntryFold (Observation cutoffClocks sampledBody geometricBody negativeBody uniformAllowance
  uniformDenominator sampled_fold_distance cutoff_clocks_positive input_clocks_of_cutoff)
open PrimeRemainderHarmonicBound (SmoothingData logNum)
open PrimeRemainderEntryFold (weightedBody)
open PrimeRemainderDecaySchedule (negative_fold_at_precision weightClockFloor negativeCost)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The power error at a prescribed radius is linear in the row error. -/
def logPowerMultiplier (R k : PTm n) : PTm n :=
  k*pw (R+two) (pred k)

/-- The three positive observation errors each receive one third of
the requested inverse-precision budget. -/
def budgets (data : Observation) (T x : PTm n) : Fm PTm n :=
  let E := pw (scalarAt data.grid.scale x) (num 3)
  let R := scalarAt data.logRadius x
  let k := scalarAt data.order x
  let J := logPowerMultiplier R k
  let H := scalarAt data.length x
  let P := scalarAt data.tolerance x
  let S := scalarAt data.grid.denominator x
  let L := unit (scalarAt data.logarithmClock x)
  le (num 3*T*pw R k) P ⋏ le (num 3*T*(J*E)) S ⋏ le (num 3*T*(J*(two+two*(E*H)))) L

theorem allowance_paid (data : Observation) (T x : PTm n) (h : Γ ⊢[PRAAx] budgets data T x) :
    Γ ⊢[PRAAx] le (T*uniformAllowance data x) (uniformDenominator data x) := by
  let E := pw (scalarAt data.grid.scale x) (num 3)
  let R := scalarAt data.logRadius x
  let k := scalarAt data.order x
  let J := logPowerMultiplier R k
  let H := scalarAt data.length x
  let P := scalarAt data.tolerance x
  let S := scalarAt data.grid.denominator x
  let L := unit (scalarAt data.logarithmClock x)
  let D := uniformDenominator data x
  have a : Γ ⊢[PRAAx] le ((num 3*T*pw R k)*(S*L)) D :=
    le_congr (.eqRefl _) (by unfold D uniformDenominator; ipra_ring)
      (mul_le_mul_right (S*L) h.andE₁)
  have b : Γ ⊢[PRAAx] le ((num 3*T*(J*E))*(P*L)) D :=
    le_congr (.eqRefl _) (by unfold D uniformDenominator; ipra_ring)
      (mul_le_mul_right (P*L) h.andE₂.andE₁)
  have c : Γ ⊢[PRAAx] le ((num 3*T*(J*(two+two*(E*H))))*(P*S)) D :=
    le_congr (.eqRefl _) (by unfold D uniformDenominator; ipra_ring)
      (mul_le_mul_right (P*S) h.andE₂.andE₂)
  have total := add_le_add₂ a (add_le_add₂ b c)
  refine mul_le_cancel_at (Prf.eqRefl (succ (num 2))) ?_
  exact le_congr (by unfold uniformAllowance budget J logPowerMultiplier; ipra_ring) (by ipra_ring) total

private theorem mass_bound (M F N R : PTm n) (hR : Γ ⊢[PRAAx] le N (unit R)) :
    Γ ⊢[PRAAx] le (two*fact N*(logNum M F N+num 4*F))
      ((two*(R+num 4))*(fact N*F)) := by
  have interval := HarmonicChebyshev.S_mono F (mul_le_mul_left M hR)
  have log : Γ ⊢[PRAAx] le (logNum M F N) (R*F) :=
    Order.monus_le_of_le_add (le_trans interval (HarmonicLogPow2.S_pow2 M F R))
  exact le_congr (.eqRefl _) (by ipra_ring)
    (mul_le_mul_left (two*fact N) (add_le_add₂ log (le_refl (num 4*F))))

/-- Scale the positive error to the original arithmetic normalization.
The cutoff only enters through a dyadic upper radius. -/
theorem positive_fold_at_precision (data : Observation) (smoothing : SmoothingData) (T x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt smoothing.cutoff x))
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x)
      (scalarAt smoothing.horizon x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x)
    (hT : Γ ⊢[PRAAx] le one T)
    (hBudget : Γ ⊢[PRAAx] budgets data ((two*(scalarAt data.logRadius x+num 4))*T) x) :
    let N := scalarAt smoothing.cutoff x
    let F := fact (scalarAt smoothing.horizon x)
    let W := arithmeticCoefficient smoothing
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody W (sampledBody data)) (succ N) x)
      (sum (weightedBody W (geometricBody data)) (succ N) x)
      (fact N*F) T := by
  intro N F W
  let R := scalarAt data.logRadius x
  let M := scalarAt smoothing.mesh x
  let C := two*(R+num 4)
  let A := uniformAllowance data x
  let D := uniformDenominator data x
  let B := fact N*F
  let Q := two*fact N*(logNum M F N+num 4*F)
  have hD : Γ ⊢[PRAAx] le one D := cutoff_clocks_positive data N x hClocks
  have hR : Γ ⊢[PRAAx] le N (unit R) := hClocks.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have mass : Γ ⊢[PRAAx] le Q (C*B) := mass_bound M F N R hR
  have err : Γ ⊢[PRAAx] le ((C*T)*A) D := allowance_paid data (C*T) x hBudget
  have cross : Γ ⊢[PRAAx] le ((A*Q)*T) (B*D) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (A*T) mass))
      (mul_le_mul_left B err)
  exact distance_radius_mono _ _ (A*Q) D B T hD hT cross
    (sampled_fold_distance data smoothing x hN hMesh hL hHorizon hD
      (input_clocks_of_cutoff data N x hClocks))

/-- Read the sampled arithmetic series against the original negative entry
fold with one precision shared by the two signed errors. -/
theorem signed_fold_at_precision (data : Observation) (smoothing : SmoothingData) (T x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt smoothing.cutoff x))
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x)
      (scalarAt smoothing.horizon x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x)
    (hK : Γ ⊢[PRAAx] le (weightClockFloor (scalarAt smoothing.cutoff x) (scalarAt data.order x)
      (scalarAt data.tolerance x)) (scalarAt data.weightClock x))
    (hT : Γ ⊢[PRAAx] le one T)
    (hBudget : Γ ⊢[PRAAx] budgets data ((two*(scalarAt data.logRadius x+num 4))*T) x)
    (hPay : Γ ⊢[PRAAx] le
      (T*negativeCost (pw (scalarAt data.grid.scale x) (num 3)) (scalarAt data.order x))
      (succ (scalarAt data.grid.denominator x))) :
    let N := scalarAt smoothing.cutoff x
    let F := fact (scalarAt smoothing.horizon x)
    let W := arithmeticCoefficient smoothing
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody W (sampledBody data)) (succ N) x)
      (sum (weightedBody W (negativeBody data)) (succ N) x)
      (two*fact N*F) T := by
  intro N F W
  let B := fact N*F
  have pos := positive_fold_at_precision data smoothing T x hN hMesh hL hHorizon hClocks hT hBudget
  have neg := negative_fold_at_precision data smoothing T x hMesh hHorizon hClocks hK hT hPay
  have both := distance_triangle_same _ _ _ B B T hT pos neg
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold B; ipra_ring) (.eqRefl _) both

open SignedGammaWindowSelection (Grid)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderDecaySchedule (last_cutoff_ge_dyadic last_cutoff_le_power)

/-- A cofinal scan with one row beyond an integral multiple of its
denominator. -/
def scanHorizon (grid : Grid) (r : PTm 1) : PTm 1 :=
  succ (grid.denominator*r)

/-- Use a log radius determined before enlarging the grid denominator.
The last included row reaches the prescribed dyadic analytic cutoff. -/
theorem geometric_scan_window (grid : Grid) (r : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x)) :
    let R := scalarAt r x
    let E := pw (scalarAt grid.scale x) (num 3)
    let H := scanHorizon grid r
    Γ ⊢[PRAAx] le (unit R) (scalarAt (lastCutoff grid (pred H)) x) ⋏
      le (scalarAt (lastCutoff grid H) x) (unit (num 4*(E*succ R))) := by
  intro R E H
  let S := scalarAt grid.denominator x
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le ha (num 3)
  have hRead : scalarAt H x = succ (S*R) := by
    simp only [H,scanHorizon,scalarAt,S,R,PTm.subst_succ,PTm.subst_mul]
  have hPred : scalarAt (pred H) x = pred (scalarAt H x) := by
    simp only [scalarAt,pred,ConciseIPRA.PTm.subst_app]
    congr 1
    funext i
    fin_cases i
    rfl
  have hPredEq : Γ ⊢[PRAAx] scalarAt (pred H) x ≐ S*R := by
    rw [hPred,hRead]
    exact pred_succ _
  have lo : Γ ⊢[PRAAx] le (S*R) (E*scalarAt (pred H) x) :=
    le_congr (one_mul _) (congrMul (.eqRefl _) hPredEq.eqSymm) (mul_le_mul_right (S*R) hE)
  have rh : Γ ⊢[PRAAx] le (scalarAt H x) (S*succ R) := by
    rw [hRead]
    exact le_of_eq_add (d := pred S)
      ((congrMul (.eqRefl S) (.eqRefl _)).eqTrans ((mul_succ _ _).eqTrans
        ((congrAdd (.eqRefl _) (Common.pos_of_one_le hS)).eqTrans (by ipra_ring))))
  have hi : Γ ⊢[PRAAx] le (E*scalarAt H x) (S*(E*succ R)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left E rh)
  have nine : Γ ⊢[PRAAx] le (num 9) (unit (num 4)) :=
    le_congr (.eqRefl _) (pw_numeral 2 4).eqSymm (le_of_eq_add (d := num 7) (by ipra_ring))
  have pad : Γ ⊢[PRAAx] le (pw (num 9) (E*succ R)) (unit (num 4*(E*succ R))) :=
    le_congr (.eqRefl _) (pw_pow two (num 4) (E*succ R)) (pw_le_pw _ nine)
  exact .andI (last_cutoff_ge_dyadic grid (pred H) R x hS lo)
    (le_trans (last_cutoff_le_power grid H (E*succ R) x hS hi) pad)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderObservationSchedule
