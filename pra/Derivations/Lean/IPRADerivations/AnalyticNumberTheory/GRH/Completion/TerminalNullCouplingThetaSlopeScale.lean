import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeDivisibility
import IPRADerivations.DiophantineNumberTheory.LinearCongruenceScale

/-! # Transfer both slope divisibility tests from a scaled comparison

The shared precision requirement concerns the stronger check on the
first b coordinates. Its divisor also covers the full packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (vector_divisible_of_scaled)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slope_divisible_of_scaled {q p D b j t A B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le two j)
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t)
    (hb : Γ ⊢[PRAAx] le b D)
    (reserve : Γ ⊢[PRAAx] dvd (gcd (inst2 derivativeWeight j p*p) q*t) q)
    (eq : Γ ⊢[PRAAx] scalarVector q D t A ≐ scalarVector q D t B)
    (div : Γ ⊢[PRAAx] slopeDivisible q p D b j A) :
    Γ ⊢[PRAAx] slopeDivisible q p D b j B := by
  have hc := derivative_weight_pos p j hp hj
  have pos := le_trans Common.one_le_two hp.andE₁
  exact .andI
    (vector_divisible_of_scaled hq hc ht (le_refl _) (reserve_factor hc pos ht reserve) eq div.andE₁)
    (vector_divisible_of_scaled hq (Common.one_le_mul _ _ hc pos) ht hb reserve eq div.andE₂)

#print axioms slope_divisible_of_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
