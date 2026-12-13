import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDigits
import IPRADerivations.Foundations.RadixUniqueness
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

/-! Every index in the radix box, including a missing coefficient,
is encoded by its own decoded counts. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open TerminalFillingKronecker (labelRange substitutedExponent)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open SourceCoefficientReductionRadix (eq_of_digits)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_digit_range (b N j : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] labelRange (degreeCounts b j N) N b := by
  unfold labelRange
  ipra_enter [hi] with [hb] using [subst_degreeCounts]
  exact lt_congr (degree_counts_at _ _ _ _ hi).eqSymm (.eqRefl _)
    (div_mod_at (Common.pos_of_one_le hb)).andE₂

theorem reencode_degree (b N j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) :
    Γ ⊢[PRAAx] substitutedExponent (degreeCounts b j N) b N ≐ j := by
  have h := degree_digit_range b N j hb
  refine eq_of_digits b N _ j hb (entry_exponent_lt _ _ _ h) hj ?_
  simp only [Syn.shift,substitutedExponent,subst_ap2,subst_pairT,subst_degreeCounts]
  exact (entry_exponent_digit _ _ _ _ (degree_digit_range _ _ (Syn.shift j)
    (Order.shift_one_le hb).wk) Prf.hyp0).eqTrans (degree_counts_at _ _ _ _ Prf.hyp0)

theorem degree_exponent (p J b N j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw b N)) :
    Γ ⊢[PRAAx] kroneckerExponent p J b (degreeCounts b j N) N ≐ pw p J*j :=
  (kronecker_scale p J b _ N).eqTrans (congrMul (.eqRefl _) (reencode_degree b N j hb hj))

#print axioms degree_digit_range
#print axioms reencode_degree
#print axioms degree_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
