import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FrameNormalization
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.OrderTactics

/-! Recover invertibility of a frame period from a square bound.
This also excludes the empty family without assuming positivity. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem period_of_square (p m r b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] m*r ≐ b*b) (hb : Γ ⊢[PRAAx] neg (dvd p b)) :
    Γ ⊢[PRAAx] le one m ⋏ neg (dvd p m) := by
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have nd : Γ ⊢[PRAAx] neg (dvd p m) := by
    exact .impI (.orE (euclid_lemma_at hp.wk (dvd_congr eq.wk (dvd_mul' pos.wk r Prf.hyp0)))
      (hb.wk.wk.impE Prf.hyp0) (hb.wk.wk.impE Prf.hyp0))
  exact .andI (OrderTactics.one_le_of_ne_zero
    (.impI (nd.wk.impE (dvd_congr (Prf.eqSymm Prf.hyp0) (rem_zero p))))) nd

#print axioms period_of_square

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
