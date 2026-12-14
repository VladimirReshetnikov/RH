import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! The correction exponent pays the full factorial cost. The remaining
algebra factor uses only the unit power and the digit-sum surplus. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Combinatorics.KummerDigits (ds)
open TerminalJetExponential (scales rootExponent factorialCost subst_factorialCost digit_surplus)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paidPower (q F R S X U p C m : PTm n) :=
  monicMul q F R S (monicPower q F R S U (factorialCost p m)) (monicPower q F R S X (C * ds p m))
ipra_subst paidPower [subst_monicMul,subst_monicPower,subst_factorialCost,ds]

theorem correction_power (q F R S X U p D I C m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U) :
    Γ ⊢[PRAAx] monicPower q F R S X (rootExponent p I m) ≐
      scalarVector q F (pw p (factorialCost p m)) (paidPower q F R S X U p C m) := by
  ipra_rw [digit_surplus p D I C m hp hs,monic_power_add _ _ _ _ _ _ _ hq hF hR,
    monic_power_blocks q F R S p D X U _ hq hF hR root] using [subst_monicPower,subst_monicMul]
  exact monic_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)

#print axioms subst_paidPower
#print axioms correction_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
