import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerFactorModes

/-! The predecessors partition the positive-degree words by their last
direction. Clear the common degree before summing and cancelling. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

theorem modes_prefix (b j N i : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) (hi : Γ ⊢[PRAAx] le i N) :
    let A := degreeCounts b j N
    Γ ⊢[PRAAx] totalDegree A N * modes b j N i ≐ totalDegree A i * multinomial A N := by
  dsimp only [modes,totalDegree]
  ipra_sum_lin on i [hv] with [hb,hj,hi] using [subst_degreeCounts,subst_multinomial]
  rw [degree_body_at]
  exact (congrMul (.eqRefl _) (mode_at _ _ _ _)).eqTrans
    (mode_ratio _ _ _ _ hb hj (lt_of_lt_of_le hv hi))

theorem modes_total (b j N : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hpos : Γ ⊢[PRAAx] le one (totalDegree (degreeCounts b j N) N)) :
    Γ ⊢[PRAAx] modes b j N N ≐ multinomial (degreeCounts b j N) N :=
  Common.mul_cancel_eq (Common.pos_of_one_le hpos) (modes_prefix b j N N hb hj (le_refl _))

#print axioms modes_prefix
#print axioms modes_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
