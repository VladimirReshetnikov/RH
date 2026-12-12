import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLogReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexBound
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! Compare the source index bit length with the actual arithmetic
weight logarithm. Its squared ratio is at most nine. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexBinary

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder (binary_length_le_of_le_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open PrimeRemainderAdmissibleMultiple (baseExponent weightBase weight_base_window)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open QuarticTaylorBudgets (strictBinaryLength)

variable {Γ : List (Fm PTm 1)}

theorem length (M q N : PTm 1) (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (h : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] le (strictBinaryLength (weightBase q N)*logDenominator M N)
      (num 3*logNumerator M q N) := by
  let F := logDenominator M N
  let J := baseExponent N
  let b := weightBase q N
  have w := (weight_base_window q N hq (le_trans Common.one_le_two hN) h).andE₂
  have pos : Γ ⊢[PRAAx] le one b := le_trans (pw_one_le Common.one_le_two _) w.andE₁
  have digits : Γ ⊢[PRAAx] le (strictBinaryLength b) (succ J) :=
    binary_length_le_of_le_pow _ _ (by ipra_le! with [eq_add_of_le pos,w.andE₂] using [lt,b,J])
  have log := (TerminalLogReserve.log_reserve M q N hM hq hN h).andE₂
  have room : Γ ⊢[PRAAx] le (two*(M*pw two J)) F := by
    have read : Γ ⊢[PRAAx] two*(M*pw two J) ≐ M*pw two (succ J) := by ipra_pow_eq
    exact le_congr read.eqSymm (.eqRefl _) (le_trans (le_succ_self _) (le_fact _))
  have low := (cutoff_log_dyadic_bounds M F b J (succ J) hM w.andE₁ (le_of_lt w.andE₂)).andE₁
  refine le_trans (mul_le_mul_right _ digits) ?_
  ipra_le! with [log,low,room] using [logNumerator,b,F]

#print axioms length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexBinary
