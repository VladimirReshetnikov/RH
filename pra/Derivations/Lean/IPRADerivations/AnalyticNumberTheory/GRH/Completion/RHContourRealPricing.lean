import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealDemand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialStages
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionProgram

/-! An explicit cap for the intermediate model. With width L we can
use a model bound of 2^(2L), because the initial demand grows linearly
in the final precision when the path is fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealPricing

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleAssembly (initialDemand)
open ActualScheduleFamily (stageGrid at_stage)
open ChartRecentringGuard (constantCap capAt lengthSum)
open DecayGridConcrete (scalarAt_var)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open MomentCapsSchedule (capLength cap_length_at)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open RHContourCorrectionProgram (radius)
open RHContourInitialStages (ceiling)
open RHContourListLengths (slope)
open RHContourRealClocks (extra finalCost)
open SignedGammaWindowSelection.Grid (scalarAt)
open SlackScheduleProgram (slackOffset shiftCeil)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bound (L : PTm n) := unit (two*L)

def charge (q d J t F M : PTm n) :=
  let E := num 3*F
  let R := (slope q d J*ceiling q d J t+two)*(M*E)
  (M*E+M*E)+two*(E*R)

def minimum (q d J t F M T : PTm n) :=
  num 32+num 24*T+binaryLength (charge q d J t F M)

private theorem shift (g : Grid) (x : PTm n) (u : Γ ⊢[PRAAx] scalarAt g.shiftNumerator x ≐ one) :
    Γ ⊢[PRAAx] shiftCeil (stageGrid g) x ≐ one := by
  have first : Γ ⊢[PRAAx] scalarAt (stageGrid g).shiftNumerator (pairT zero x) ≐ one :=
    (at_stage g.shiftNumerator zero x).eqTrans u
  unfold shiftCeil
  ipra_rw [first]
  exact Division.quo_eq_mul (.eqRefl _) (by ipra_ring)

theorem bits (X L : PTm n) (hx : Γ ⊢[PRAAx] le X (num 32*bound L)) :
    Γ ⊢[PRAAx] le (binaryLength X) (num 5+two*L) :=
  binary_length_le_of_unit _ _ (le_congr (.eqRefl _)
    ((pw_add two (num 5) (two*L)).eqTrans (congrMul (pw_numeral 2 5) (.eqRefl _))).eqSymm hx)

theorem price (g : Grid) (c : PTm 1) (x L A : PTm n)
    (u : Γ ⊢[PRAAx] scalarAt g.shiftNumerator x ≐ one)
    (eq : Γ ⊢[PRAAx] capAt c x ≐ radius (bound L) A)
    (ha : Γ ⊢[PRAAx] le A (bound L)) (hl : Γ ⊢[PRAAx] le (num 32) L) :
    Γ ⊢[PRAAx] le (finalCost g c x) (num 256*L) := by
  have pos : Γ ⊢[PRAAx] le one (bound L) := unit_positive _
  have step : Γ ⊢[PRAAx] le (two*(two*(capAt c x+one))) (num 32*bound L) := by
    ipra_le! with [eq,ha,pos] using [radius]
  have h3 := bits (num 3*(capAt c x+one)) L (by ipra_le! with [step])
  have h4 := bits _ _ step
  have h1 := bits (succ (capAt c x)) L (by ipra_le! with [step])
  unfold finalCost slackOffset lengthSum
  rw [cap_length_at]
  ipra_le! with [h3,h4,h1,hl,shift g x u]

theorem program {Γ : List (Fm PTm 1)} (W E D L A : PTm 1) (ha : Γ ⊢[PRAAx] le A (bound L))
    (hl : Γ ⊢[PRAAx] le (num 32) L) :
    Γ ⊢[PRAAx] le (RHContourRealProgram.floor W E D (radius (bound L) A)) (num 256*L) := by
  let c := radius (bound L) A
  let g := RHContourRealProgram.grid W E D c zero zero zero zero
  have u : Γ ⊢[PRAAx] scalarAt g.shiftNumerator (var 0) ≐ one := by
    rw [scalarAt_var]
    exact .eqRefl _
  have eq : Γ ⊢[PRAAx] capAt c (var 0) ≐ c := by
    have same : capAt c (var 0 : PTm 1) = Syn.subst var c :=
      congrArg (Syn.subst · c) (funext fun i => by fin_cases i; rfl)
    rw [same,Syn.subst_id]
    exact .eqRefl _
  exact price g c (var 0) L A u eq ha hl

/-- Pay any static multiple of the initial demand. The allowance for
the path uses its length, independently of the terminal model value. -/
theorem absorb (g : Grid) (c : PTm 1) (T x P L X : PTm n)
    (hp : Γ ⊢[PRAAx] le (finalCost g c x) P)
    (high : Γ ⊢[PRAAx] le P (num 1024*L))
    (hl : Γ ⊢[PRAAx] le (num 32+num 24*T+binaryLength X) L) :
    Γ ⊢[PRAAx] le (X*initialDemand (constantCap c) (extra g c) T P x) (bound L) := by
  have upper : Γ ⊢[PRAAx] le P (unit (num 10)*unit L) :=
    le_trans high (le_congr (.eqRefl _) (congrMul (pw_numeral 2 10).eqSymm (.eqRefl _))
      (mul_le_mul_left _ (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _))))
  have est := Common.mul_le_mul (binary_length_correct (Γ := Γ) X).andE₁
    (le_trans (RHContourRealDemand.initial g c T P x hp) (mul_le_mul_left _ upper))
  have room : Γ ⊢[PRAAx] le (binaryLength X+(num 24*T+(num 10+L))) (two*L) := by ipra_le! with [hl]
  exact le_trans est (le_congr (by ipra_pow_eq using [unit]) (.eqRefl _) (unit_monotone room))

#print axioms program
#print axioms absorb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealPricing
