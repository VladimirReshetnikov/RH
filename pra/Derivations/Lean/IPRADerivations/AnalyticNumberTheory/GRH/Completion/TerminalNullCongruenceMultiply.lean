import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCongruenceEmbed

/-! Agreement passes to multiplication when the two original factors
are integral. Keeping the product of both errors avoids any normal-form
assumption on the replacement factors. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qzero qadd qmul subst_qadd subst_qmul)
open GaussianRationalMetric (qnegative qsub subst_qnegative subst_qsub)
open SpreadCodedPAdicIntegrality (qDivisible qIntegral subst_qDivisible subst_qIntegral
  qDivisible_QF qIntegral_QF qDivisible_congr qIntegral_congr qDivisible_congr_exp
  qDivisible_qzero qDivisible_qadd qDivisible_qmul qDivisible_qnegative qDivisible_mono)
open SpreadCodedPAdicIntegrality (qDivisible_qsub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem q_agree_negative {p k x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qAgrees p k x y) :
    Γ ⊢[PRAAx] qAgrees p k (qnegative x) (qnegative y) := by
  have e : Γ ⊢[PRAAx] qnegative (qsub x y) ≐ qsub (qnegative x) (qnegative y) := by
    ipra_gauss_eq
  exact qDivisible_congr p k e (qDivisible_qnegative hp h)

theorem q_agree_sub {p k x x' y y' : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] qAgrees p k x x') (g : Γ ⊢[PRAAx] qAgrees p k y y') :
    Γ ⊢[PRAAx] qAgrees p k (qsub x y) (qsub x' y') :=
  q_agree_add hp h (q_agree_negative hp g)

theorem q_integral_mul {p x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] qIntegral p x) (hy : Γ ⊢[PRAAx] qIntegral p y) :
    Γ ⊢[PRAAx] qIntegral p (qmul x y) :=
  qDivisible_congr_exp p _ (add_zero zero) (qDivisible_qmul hp hx hy)

theorem q_agree_mul {p k x x' y y' : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] qIntegral p x) (hy : Γ ⊢[PRAAx] qIntegral p y)
    (h : Γ ⊢[PRAAx] qAgrees p k x x') (g : Γ ⊢[PRAAx] qAgrees p k y y') :
    Γ ⊢[PRAAx] qAgrees p k (qmul x y) (qmul x' y') := by
  have e : Γ ⊢[PRAAx] qsub
      (qadd (qmul (qsub x x') y) (qmul x (qsub y y'))) (qmul (qsub x x') (qsub y y')) ≐
      qsub (qmul x y) (qmul x' y') := by ipra_gauss_eq
  have left := qDivisible_congr_exp p _ (add_zero k) (qDivisible_qmul hp h hy)
  have right := qDivisible_congr_exp p _ (zero_add k) (qDivisible_qmul hp hx g)
  have both := qDivisible_mono hp (le_add_right k k) (qDivisible_qmul hp h g)
  exact qDivisible_congr p k e (qDivisible_qsub hp (qDivisible_qadd hp left right) both)

#print axioms q_agree_negative
#print axioms q_agree_sub
#print axioms q_integral_mul
#print axioms q_agree_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
