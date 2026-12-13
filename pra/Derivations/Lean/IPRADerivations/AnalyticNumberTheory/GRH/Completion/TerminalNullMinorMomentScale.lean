import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentAlive
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber

/-! Reflect divisibility through a natural scaling. The shift u on
the precision cancels the factor p^u even when the lift index is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_power (p u k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] dvd (pw p (u+k)) (pw p u * x)) :
    Γ ⊢[PRAAx] dvd (pw p k) x := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine GcdFiber.dvd_cancel (Common.pos_of_one_le (pw_one_le pos u))
    (Common.pos_of_one_le (pw_one_le pos k)) ?_
  exact (congrAp2 remF (.eqRefl _) (pw_add p u k).eqSymm).eqTrans h

theorem scaled_reflect (p u k z x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] z ≐ natCode (pw p u * x)) (hd : Γ ⊢[PRAAx] sDivisible p (u+k) z) :
    Γ ⊢[PRAAx] rem x (pw p k) ≐ zero :=
  cancel_power p u k x hp (dvd_congr (numerator_nat _) (sDivisible_congr p _ h hd).andE₂)

#print axioms cancel_power
#print axioms scaled_reflect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
