import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaScalarComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUnweightedRate

/-! Use the same small nonzero displacement at two normalization
heights. Cross multiplication eliminates the common factor without
assuming the original section is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaScalarPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiSigmaChartIdentity (stepF stepData)
open TerminalVacuumJacobiSigmaName (candidateF candidateData candidate_name)
open TerminalVacuumJacobiSigmaNormalize (scalarF scalar sigmaF sigma)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name tick budget)
open TerminalVacuumJacobiSigmaUnweightedRatio (quotientF quotient)
open TerminalVacuumJacobiSigmaUnweightedRate (radius clock unweighted_ratio)
open TerminalVacuumJacobiSignedGeometry (size)
open private step_name from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUnweightedRatio

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem balance (m d H L : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF scalarF quotientF) (multiplyF scalarF quotientF)
      (multiplyData scalarF quotientF (scalar d H) (quotient m d L u v))
      (multiplyData scalarF quotientF (scalar d L) (quotient m d H u v)) := by
  ipra_name_ring with [step_name m d u v hm hd step,scalar_name d H hd,scalar_name d L hd,
    candidate_name m d u v hm hd] using [quotientF,quotient,sigmaF,sigma]

theorem compare_at (d H L t : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] distanceBounded (ap2 scalarF t (scalar d H)) (ap2 scalarF t (scalar d L))
      (budget d H L) (unit t) := by
  let u : ZT n := ZT.ofNat zero
  let v : ZT n := ZT.ofNat one
  let m := unit (radius d H t + radius d L t) * size u v
  have step : Γ ⊢[PRAAx] le one (size u v) :=
    le_trans (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl _)) (le_add_left _ _)
  have hm : Γ ⊢[PRAAx] le one m := Common.one_le_mul _ _ (unit_positive _) step
  let j := t + (clock m d H t u v + clock m d L t u v)
  let x := quotient m d L u v
  let y := quotient m d H u v
  have jl : Γ ⊢[PRAAx] le (clock m d L t u v) j := le_trans (le_add_left _ _) (le_add_left _ _)
  have jr : Γ ⊢[PRAAx] le (clock m d H t u v) j := le_trans (le_add_right _ _) (le_add_left _ _)
  have left := unweighted_ratio m d L t (tick quotientF d H x j) u v hm hd hL step
    (mul_le_mul_right _ (unit_monotone (le_add_left _ _))) (le_trans jl (le_add_right _ _))
  have right := unweighted_ratio m d H t (tick quotientF d L y j) u v hm hd hH step
    (mul_le_mul_right _ (unit_monotone (le_add_right _ _))) (le_trans jr (le_add_right _ _))
  exact TerminalVacuumJacobiSigmaScalarComparison.compare quotientF d H L x y t j hd
    (le_add_right _ _) left right (balance m d H L u v hm hd step)

#print axioms compare_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaScalarPair
