import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalWeightBase
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics

/-! The literal weight-base logarithm leaves room for a hundred
charges of one lower logarithmic degree. This uses the dyadic
interval already paid for by the selected far cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLogReserve

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open PrimeRemainderAdmissibleMultiple
  (baseExponent cutoffExponent weightBase weightBaseHorizon weight_base_window)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)

variable {Γ : List (Fm PTm 1)}

theorem log_reserve (M q N : PTm 1)
    (hM : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le two N) (conductor : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] le one (logDenominator M N) ⋏
      le (num 100*logDenominator M N) (logNumerator M q N) := by
  let F := logDenominator M N
  let J := baseExponent N
  let b := weightBase q N
  have blogPos : Γ ⊢[PRAAx] le one (blog N) :=
    le_of_pw_two_lt_succ (lt_of_le_of_lt (by ipra_pow_le : Γ ⊢[PRAAx] le (pw two one) N)
      (lt_blog_all N))
  have digits : Γ ⊢[PRAAx] le two (cutoffExponent N) := Common.succ_le_succ blogPos
  have scale : Γ ⊢[PRAAx] le (num 64) (pw (cutoffExponent N) (num 6)) := by
    ipra_pow_le with [digits]
  have budget : Γ ⊢[PRAAx] le (num 201*F) (J*F) :=
    mul_le_mul_right F (by ipra_le! with [scale] using [J,baseExponent])
  have room : Γ ⊢[PRAAx] le (two*(M*pw two J)) F := by
    have read : Γ ⊢[PRAAx] two*(M*pw two J) ≐ M*pw two (succ J) := by ipra_pow_eq
    exact le_congr read.eqSymm (.eqRefl _) (le_trans (le_succ_self _) (le_fact _))
  have interval := weight_base_window q N hq (le_trans Common.one_le_two hN) conductor
  have low := (cutoff_log_dyadic_bounds M F b J (succ J) hM
    interval.andE₂.andE₁ (le_of_lt interval.andE₂.andE₂)).andE₁
  refine .andI (factorial_positive _) (Common.mul_cancel_le Common.one_le_two ?_)
  unfold logNumerator
  ipra_le! with [le_trans budget low,room]

#print axioms log_reserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLogReserve
