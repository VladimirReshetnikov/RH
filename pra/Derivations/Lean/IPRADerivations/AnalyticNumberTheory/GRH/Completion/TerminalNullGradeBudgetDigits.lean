import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetMultinomial

/-! A check using scalar degrees and exponents suffices to put a
ledger inside a live coefficient. Unused slots are a second vector. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingKronecker (totalDegree substitutedExponent mergeCounts subst_mergeCounts
  merged_counts_at merge_counts_total_degree merge_counts_exponent substituted_exponent_digit
  zero_counts_total_degree zero_counts_exponent)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inside_exponent (A N d e : PTm n)
    (small : Γ ⊢[PRAAx] le (totalDegree A N) d)
    (eq : Γ ⊢[PRAAx] substitutedExponent A (succ d) N ≐ e) :
    Γ ⊢[PRAAx] inside A (degreeCounts (succ d) e N) N := by
  ipra_rw [eq.eqSymm] using [subst_inside,subst_degreeCounts]
  unfold inside
  ipra_enter [hi] with [small] using [totalDegree,substitutedExponent,subst_degreeCounts,
    subst_ap2,subst_pairT,subst_entry]
  exact le_congr (.eqRefl _)
    ((degree_counts_at _ _ _ _ hi).eqTrans (substituted_exponent_digit _ _ _ _ small hi)).eqSymm
    (le_refl _)

theorem inside_part (A B L N : PTm n)
    (h : Γ ⊢[PRAAx] inside (mergeCounts A B N) L N) :
    Γ ⊢[PRAAx] inside A L N := by
  unfold inside
  ipra_enter [hi] using [subst_entry]
  have hi' := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_mergeCounts] at hi'
  exact le_trans (le_congr (.eqRefl _) (merged_counts_at _ _ _ _ hi).eqSymm (le_add_right _ _)) hi'

theorem inside_padded (A B N d e : PTm n)
    (small : Γ ⊢[PRAAx] le (totalDegree A N + totalDegree B N) d)
    (eq : Γ ⊢[PRAAx] substitutedExponent A (succ d) N + substitutedExponent B (succ d) N ≐ e) :
    Γ ⊢[PRAAx] inside A (degreeCounts (succ d) e N) N :=
  inside_part A B _ _ (inside_exponent _ _ _ _
    (le_congr (merge_counts_total_degree _ _ _).eqSymm (.eqRefl _) small)
    ((merge_counts_exponent _ _ _ _).eqTrans eq))

#print axioms inside_exponent
#print axioms inside_part
#print axioms inside_padded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
