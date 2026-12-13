import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiDivides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensorDiscriminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

/-! Every local prime with room for the trace tests already avoids the two discriminant factors at an ordinary conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (phi_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiDivides (phi_divides_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open CenteredGeometricPrimeModelGuard (totient_positive)
open SpreadNeighborOrdinaryConductor (base_totient)

variable {p : PTm n}

theorem totient_le {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] dvd d q) : Γ ⊢[PRAAx] le (phi d) (phi q) :=
  dvd_le' (Common.pos_of_one_le (totient_positive _ hd))
    (phi_divides_at (Common.pos_of_one_le hd) h) (Common.pos_of_one_le (totient_positive _ hq))

theorem avoids_level (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (room : Γ ⊢[PRAAx] le (succ (num 4*phi q)) p) :
    Γ ⊢[PRAAx] neg (rem q p ≐ zero) := by
  have d := le_trans (le_succ_self one) hp.andE₁
  have t := totient_positive _ hq
  refine .impI ?_
  have e := le_congr (phi_prime hp.wk) (.eqRefl _) (totient_le d.wk hq.wk Prf.hyp0)
  exact lt_irrefl p _ (by ipra_le! with [e,(eq_add_of_le d).wk,room.wk,t.wk])

theorem ordinary_lower (hq : Γ ⊢[PRAAx] le one q)
    (base : Γ ⊢[PRAAx] dvd (num 18480) q) :
    Γ ⊢[PRAAx] le two q ⋏ le (num 3840) (phi q) := by
  have d : Γ ⊢[PRAAx] le one (num 18480) := by ipra_le!
  have e := dvd_le' (Common.pos_of_one_le d) base (Common.pos_of_one_le hq)
  exact .andI (by ipra_le! with [e]) (le_congr base_totient (.eqRefl _) (totient_le d hq base))

theorem tensor_guard (hq : Γ ⊢[PRAAx] le one q)
    (base : Γ ⊢[PRAAx] dvd (num 18480) q)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (room : Γ ⊢[PRAAx] le (succ (num 4*phi q)) p) :
    Γ ⊢[PRAAx] neg (rem (traceDisc q) p ≐ zero) := by
  ipra_obtain ⟨u,v⟩ := ordinary_lower hq base
  have large : Γ ⊢[PRAAx] lt (num 9239) p := by ipra_le! with [v,room]
  refine tensor_prime_to u hp ?_ (avoids_level hq hp room)
  ipra_rw [Euler.rem_small hp.andE₁ large]
  exact Order.ne_symm (Common.ne_of_lt (by ipra_le!))

#print axioms avoids_level
#print axioms tensor_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
