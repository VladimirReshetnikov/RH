import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetMultiple
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedNatural

/-! Recover integrality after comparison at the exact order of a positive clearing factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalNormalForm (wellFormed)
open RationalDeterminantPrimeIntegral (integral)
open Valuation (val)

variable {Γ : List (Fm PTm 1)}

theorem integral_of_cleared_agreement (p D x y : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] integral p y)
    (eq : Γ ⊢[PRAAx] agreesAt p (val p D) (multiply (natCode D) x) (multiply (natCode D) y)) :
    Γ ⊢[PRAAx] integral p x := by
  have h := FamilyNetwork.price_of_multiple p D (val p D) _ y hp (multiply_guard _ _) hy
    (le_refl _) eq
  refine TerminalIndexedValuation.integral_of_nonnegative _ _ hp hx ?_
  ipra_enter [nz] with [hp,hd,h]
  have v := natural_multiple_value p D x hp hd nz
  have price := h.impE v.andE₁
  ipra_zle zsl price with -ZT.toZ_eq v.andE₂

#print axioms integral_of_cleared_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
