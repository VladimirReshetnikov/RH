import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWord

/-! Pack a power of one variable followed by a single variable. The two
letters may coincide since the total degree fits one digit. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (degreeWord subst_degreeWord degree_word_zero degree_word_power degree_word_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def letterIndex (d u v k : PTm n) := k * pw (succ d) u + pw (succ d) v
ipra_subst letterIndex

theorem letter_power_degree (d U u k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u U) (room : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] degreeWord d U (k * pw (succ d) u) k := by
  ipra_induct_upto k using [subst_degreeWord,pw]
  · ipra_rw [zero_mul] using [subst_degreeWord]
    exact degree_word_zero _ _
  · ipra_step [ih,hi] with [hu,room] using [subst_degreeWord,pw]
    ipra_scope i sh Δ shifting [d,U,u]
    have bound := le_trans hi room
    have last := degree_word_power d' U' u' (le_trans (Common.one_le_succ _) bound) hu
    ipra_rw [succ_mul,succ_eq_add_one i] using [subst_degreeWord]
    exact degree_word_add _ _ _ _ _ _ ih last (le_congr (succ_eq_add_one _) (.eqRefl _) bound)

theorem letter_degree (d U u v k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u U) (hv : Γ ⊢[PRAAx] lt v U)
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] degreeWord d U (letterIndex d u v k) (succ k) := by
  have first := letter_power_degree d U u k hu (le_trans (le_succ_self _) room)
  have last := degree_word_power d U v (le_trans (Common.one_le_succ _) room) hv
  ipra_rw [succ_eq_add_one k] using [subst_degreeWord]
  exact degree_word_add _ _ _ _ _ _ first last (le_congr (succ_eq_add_one _) (.eqRefl _) room)

#print axioms subst_letterIndex
#print axioms letter_power_degree
#print axioms letter_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
