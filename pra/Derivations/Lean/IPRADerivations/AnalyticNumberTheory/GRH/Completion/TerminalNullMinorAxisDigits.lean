import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisAtSite

/-! Every digit of a contributing word selects a live minor and a live
source polynomial. The search is common to all sites. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalTupleExpansion (choice_body_at)
open GaussianRationalProductAlgebra (product_zero_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorSite (localLeft localRight subst_localLeft subst_localRight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liveDigit (X D Z s i : PTm n) :=
  lt i (retainedSize D s) ⋏ neg (localLeft X D s i ≐ qzero) ⋏ neg (localRight D Z s i ≐ qzero)
ipra_subst liveDigit

theorem contribution_digit (X D Z Q w s : PTm n)
    (h : Γ ⊢[PRAAx] MinorSite.contributes X D Z Q w) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] liveDigit X D Z s (digit (retainedBase D Q) w s) := by
  have fit := h.andE₂.andE₁
  have l := MinorSite.weight_live X D Q _ w fit
  have r := MinorSite.word_value (Γ := Γ) X D Z Q (retainedBase D Q) w
  refine .andI (retained_digit _ _ _ _ _ fit hs) (.andI ?_ ?_)
  · refine .impI (.impE h.andE₂.andE₂.andE₁.wk (l.wk.eqTrans ?_))
    exact product_zero_at _ _ _ _ hs.wk ((choice_body_at _ _ _ _ _).eqTrans
      ((MinorSite.left_body_at _ _ _ _ _).eqTrans Prf.hyp0))
  · refine .impI (.impE h.andE₂.andE₂.andE₂.wk (r.eqSymm.wk.eqTrans ?_))
    exact product_zero_at _ _ _ _ hs.wk ((choice_body_at _ _ _ _ _).eqTrans
      ((MinorSite.right_body_at _ _ _ _ _).eqTrans Prf.hyp0))

theorem direction_digit (T D Z Q s : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (live : Γ ⊢[PRAAx] neg (directions T D Z Q ≐ qzero))
    (hs : Γ ⊢[PRAAx] lt s Q) :
    let X := actions T D Q
    let w := MinorSite.witness X D Z Q
    Γ ⊢[PRAAx] liveDigit X D Z s (digit (retainedBase D Q) w s) :=
  contribution_digit _ _ _ _ _ _ (direction_witness T D Z Q h ok live) hs

#print axioms contribution_digit
#print axioms direction_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
