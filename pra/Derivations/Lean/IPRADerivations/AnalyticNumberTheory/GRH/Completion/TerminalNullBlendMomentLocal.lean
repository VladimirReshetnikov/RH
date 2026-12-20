import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianInteger
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentRead

/-! The only bound on the recovered coefficient concerns its index. The sampled power can be arbitrarily high. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalIntegralRows (integral_row_at)
open RationalPrimeDivisibility (qIntegral qIntegral_congr qIntegral_recode q_integral_mul)
open Primes (prime)
open MinorMoment (localSum)

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (gaussian_integer_at_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem local_integral (p W l U j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] le (quo l W) U) :
    Γ ⊢[PRAAx] qIntegral p (localSum W l U j) := by
  have hi := lt_congr (.eqRefl _) (reduced_length (Γ := Γ) U j).eqSymm
    (Order.lt_succ_of_le (Common.monus_le_self U (quo l W)))
  exact qIntegral_congr p (local_remainder W l U j hl).eqSymm
    (q_integral_mul hp (visible_integral _ _ hp)
      (qIntegral_recode hp (gaussian_integer_at_prime p _ hp
        (integral_row_at _ _ (reduced_integral U j) hi))))

#print axioms local_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
