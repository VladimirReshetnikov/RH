import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstHomogeneity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordPositive

/-! Multiplying a term of a linear power by a variable cannot produce a missing digit before the degree reaches the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_digit_positive (p F S H M d N i k w j v : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (hv : Γ ⊢[PRAAx] lt v N)
    (hw : Γ ⊢[PRAAx] lt w (count (power p F S H (linear M d N i) k)))
    (eq : Γ ⊢[PRAAx] pw (succ d) v + exponent (power p F S H (linear M d N i) k) w ≐ j) :
    Γ ⊢[PRAAx] le one (entry (degreeCounts (succ d) j N) v) := by
  have h := homogeneous_power p F S H M d N i k (le_trans (le_succ_self _) hk)
  exact LiftDual.positive_of_add _ _ _ _ _ _ (word_at _ _ _ _ _ h hw) hk hv
    ((add_comm _ _).eqTrans eq)

#print axioms power_digit_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
