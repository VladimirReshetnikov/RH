import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkAgreement

/-! One denominator order suffices for all lengths through the degree cutoff.
The credit uses at most the unused slots, and each shorter factorial divides the last. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open TerminalJetExponential (divisor divisor_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_credit_length (p D d L : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hL : Γ ⊢[PRAAx] le L d) :
    Γ ⊢[PRAAx] le (scaleCredit p D d L + L) d := by
  have low := le_congr (Γ := Γ) (one_mul L) (.eqRefl _) (mul_le_mul_right L (le_add_left one p))
  have gap := Order.monus_le_of_le_add
    (le_trans (Common.le_add_monus d L) (add_le_add_right _ low))
  have credit := le_trans (Division.quo_le_self (Common.pos_of_one_le hD)) gap
  exact le_congr (add_comm _ _) (eq_add_of_le hL).eqSymm (add_le_add_left L credit)

theorem scale_loss_uniform (p D d L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le L d) :
    Γ ⊢[PRAAx] le (scaleLoss p D d L) (val p (divisor p d)) := by
  refine le_trans (Common.monus_le_self _ _) ?_
  ipra_rw [divisor_value p L hp,divisor_value p d hp]
  have fact := le_congr (.eqRefl _) (ValuationMul.val_binom_factorials hp hL).eqSymm
    (le_trans (le_add_right _ _) (le_add_right _ _))
  exact le_congr (add_assoc _ _ _) (.eqRefl _)
    (Common.add_le_add (scale_credit_length p D d L hD hL) fact)

theorem network_scale_loss (a : FamilyNetwork n) (b D d A J L R : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] le (networkDegree a b A J L R) d) :
    Γ ⊢[PRAAx] le (scaleLoss a.p D d L) (val a.p (divisor a.p d)) :=
  scale_loss_uniform _ _ _ _ hp hD
    (coupling_bounds a.p d (chosenExponents a.edges A L) J L hp (le_trans (le_add_right _ _) hd)).andE₁

#print axioms network_scale_loss
#print axioms scale_credit_length
#print axioms scale_loss_uniform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
