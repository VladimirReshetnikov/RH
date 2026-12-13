import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentSelect

/-! Every addressed digit is at most its spaced exponent, so the
same width that admits the addresses supplies the interpolation bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem within_of_fit (p F J c b e Q U : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hU : Γ ⊢[PRAAx] le F (succ U))
    (fit : Γ ⊢[PRAAx] fits p F J c (degreeCounts b e Q) Q) :
    Γ ⊢[PRAAx] within b e Q U := by
  unfold within
  ipra_enter [hs] with [hp,hU] using [subst_degreeCounts]
  ipra_scope s sh Δ shifting [p,F,J,c,b,e,Q,U]
  have h := fit.allOpen.wk.impE hs
  have t : Δ ⊢[PRAAx] lt (inst2 addressBody s (addressData p' J' c' (degreeCounts b' e' Q'))) F' := by
    simp only [Syn.shift,subst_addressData,subst_degreeCounts] at h
    exact h
  have read := (address_body (Γ := Δ) p' J' c' (degreeCounts b' e' Q') s).eqTrans
    (congrMul (.eqRefl _) (degree_counts_at _ _ _ _ hs))
  have step := mul_le_mul_right (digit b' e' s) (pw_one_le hp (siteShift J' c' s))
  exact Common.le_of_lt_succ (lt_of_lt_of_le
    (lt_of_le_of_lt (le_congr (one_mul _) read.eqSymm step) t) hU)

#print axioms within_of_fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
