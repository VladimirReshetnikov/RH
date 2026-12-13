import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPolarMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodPoint

/-! The product of two multipliers for a fixed period depends only
on the sum of their arguments. The midpoint lives on a refined mesh,
so no parity restriction on the original two addresses is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolarMidpoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier)
open TerminalVacuumJacobiSigmaPeriodPoint (multiplier_equiv)
open TerminalVacuumJacobiSigmaPolarMultiplier (doubleF double balanced)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem midpoint (N d : PTm n) (a b r s u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent doubleF doubleF
      (multiplyData multiplierF multiplierF (multiplier N d a b u v) (multiplier N d r s u v))
      (double (two*N) d (a+r) (b+s) u v) := by
  have hm := Common.one_le_mul _ _ Common.one_le_two hN
  refine cross_trans _ _ _ _ _ _ ?_ (balanced (two*N) d (a+r) (b+s) (a-r) (b-s) u v hm hd)
  exact NameTactics.multiply_cross
    (multiplier_equiv _ _ _ _ _ _ _ _ _ hN hm hd (by ipra_lc) (by ipra_lc))
    (multiplier_equiv _ _ _ _ _ _ _ _ _ hN hm hd (by ipra_lc) (by ipra_lc))

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem equal_sums (N d : PTm n) (a b r s c e x y u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h₁ : Γ ⊢[PRAAx] ZT.eq (a+r) (c+x)) (h₂ : Γ ⊢[PRAAx] ZT.eq (b+s) (e+y)) :
    Γ ⊢[PRAAx] crossEquivalent doubleF doubleF
      (multiplyData multiplierF multiplierF (multiplier N d a b u v) (multiplier N d r s u v))
      (multiplyData multiplierF multiplierF (multiplier N d c e u v) (multiplier N d x y u v)) := by
  have hm := Common.one_le_mul _ _ Common.one_le_two hN
  have mid := multiplier_equiv (two*N) (two*N) d (a+r) (b+s) (c+x) (e+y) u v hm hm hd
    (by ipra_lc 2*𝔞 N*ZT.toZ_eq h₁) (by ipra_lc 2*𝔞 N*ZT.toZ_eq h₂)
  exact cross_trans _ _ _ _ _ _ (midpoint N d a b r s u v hN hd)
    (cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross mid mid)
      (cross_symm _ _ _ _ (midpoint N d c e x y u v hN hd)))

#print axioms midpoint
#print axioms equal_sums

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolarMidpoint
