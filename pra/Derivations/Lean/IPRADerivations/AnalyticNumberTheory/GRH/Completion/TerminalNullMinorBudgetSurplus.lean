import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetCharges

/-! Split the exact surplus between unused frame prices and
unspent filling charges. Neither component requires another quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slack_split (V D I t c W w : PTm n)
    (cost : Γ ⊢[PRAAx] le (V*D*c) (I*t))
    (charge : Γ ⊢[PRAAx] le W w) :
    Γ ⊢[PRAAx] slack V D I t w (c+W) ≐
      monus (I*t) (V*D*c) + V*D*monus w W := by
  have all := GradedExponential.combined_bound V D I c t W w cost charge
  unfold slack
  ipra_lc -natEq (eq_add_of_le all) + natEq (eq_add_of_le cost) +
    𝔞 (V*D) * natEq (eq_add_of_le charge)

theorem use_surplus (V D I t c W w l e y : PTm n)
    (cost : Γ ⊢[PRAAx] le (V*D*c) (I*t))
    (charge : Γ ⊢[PRAAx] le W w)
    (raw : Γ ⊢[PRAAx] le (V*I*l) (V*(e+D*(y+monus w W)) + monus (I*t) (V*D*c))) :
    Γ ⊢[PRAAx] remaining V D I l e t w (c+W) y := by
  unfold remaining
  ipra_rw [slack_split V D I t c W w cost charge]
  exact le_congr (.eqRefl _) (by ipra_ring) raw

#print axioms slack_split
#print axioms use_surplus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
