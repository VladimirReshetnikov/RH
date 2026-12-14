import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeMap
import IPRADerivations.Algebra.DividedPowers.WeightedPower

/-! # A quantified product law for the derivative weights

The two arguments range over all tables. This permits substitution
of the running power in a polynomial with variable degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem derivative_product (p k D R S N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] weightsMultiplicative derivativeFactor (pw p k) D R S N (pairT p k) := by
  unfold weightsMultiplicative
  ipra_enter [] with [hp,hD] using [subst_weightProduct,subst_prime,pw]
  ipra_enter [] with [hp,hD] using [subst_weightProduct,subst_prime,pw]
  exact derivative_map_mul _ _ _ _ _ _ _ _ hp hD

#print axioms derivative_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
