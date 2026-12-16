import IPRADerivations.Foundations.ExponentOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalQueryGap
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalEulerRateReport

/-! Compute a rate from each rational query with Re(s)>1. The rate
ceil(b/(a−b)) depends on its actual distance from one. A sufficiently
long report therefore pays that query's raw floor at every height. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerQueryRate

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator)
open PrincipalTaylorPrescribedBudget (majorant_caps)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalLowerBounds (lower)
open PrincipalEulerReportBudget (bits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalQueryGap (rate query_gap)

export LeanProofs.IPRA.Foundations.ExponentOrder (exponent_le_of_unit_le)

/-- For each fixed rate, this explicit lower bound for L pays its full
original mesh budget. -/
theorem budget_of_length (q J L R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (unit (bits R+num 7)) L) :
    Γ ⊢[PRAAx] le (bits R+num 7) (meshExponent q J L) := by
  let y := binaryLength (num 128*L)
  let v := num 13+num 11*(y+num 5)
  have expand : Γ ⊢[PRAAx] le L (num 128*L) := le_congr (one_mul L) (.eqRefl _) (mul_le_mul_right L (Common.one_le_succ _))
  have floor : Γ ⊢[PRAAx] le (bits R+num 7) y := exponent_le_of_unit_le (le_trans hL (le_trans expand (binary_length_correct _).andE₁))
  have padding : Γ ⊢[PRAAx] le y v := by
    dsimp [v]
    ipra_le 10*sl (zero_le y)+sl (zero_le (num 68))
  have hmaj := le_trans (Common.one_le_succ (num 17)) (majorant_caps q J hq).andE₁
  exact le_trans floor (le_trans padding (le_congr (one_mul v) (.eqRefl _) (mul_le_mul_right v hmaj)))

theorem scheduled_floor (q J L a b tp tn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (paid : Γ ⊢[PRAAx] le (bits (rate a b)+num 7) (meshExponent q J L)) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) one (floorDenominator q J L) :=
  PrincipalEulerRateReport.scheduled_floor q J L a b tp tn (rate a b) hq hb (Common.one_le_succ _) (query_gap a b hb ha) paid

theorem eventually_scheduled_floor (q J L a b tp tn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hL : Γ ⊢[PRAAx] le (unit (bits (rate a b)+num 7)) L) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) one (floorDenominator q J L) :=
  scheduled_floor q J L a b tp tn hq hb ha (budget_of_length q J L (rate a b) hq hL)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerQueryRate
