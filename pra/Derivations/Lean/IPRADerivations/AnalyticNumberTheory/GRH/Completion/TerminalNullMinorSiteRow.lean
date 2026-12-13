import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePrograms

/-! Pad each local expansion by zero up to the single network base. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalFubini (row row_entry row_sum_at)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open TerminalFillingProductAction (fillingValid subst_fillingValid subst_compactActionData subst_retainedFillingCount)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalTupleExpansion (rowProduct tupleSum expansion_total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem local_tail (X D Z s M : PTm n) :
    Γ ⊢[PRAAx] zeroTail (GaussianRationalFubini.rowBody termBody) (retainedSize D s) M
      (pairT s (programData X D Z)) := by
  unfold zeroTail
  ipra_enter [_hi,off] using [subst_retainedSize,subst_programData,subst_pairT]
  rw [← GaussianRationalFubini.row_body_at]
  exact (row_entry _ _ _ _).eqTrans ((term_body_at _ _ _ _ _).eqTrans (local_dead _ _ _ _ _ off))

theorem local_sum (X D Z Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hd : Γ ⊢[PRAAx] fillingValid (diagram D s) (count D s)) :
    Γ ⊢[PRAAx] localValue X D Z s ≐ GaussianRationalFubini.row termBody s (retainedBase D Q) (programData X D Z) := by
  refine (MinorSubst.compact_action _ _ (action_valid _ _ _ _ _ hd)).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_index_congr MinorSubst.compactBody
    (action_count _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_without_zero_tail _ _ _ _ (le_of_lt (retained_base_bound D Q s hs))
    (local_tail X D Z s _)).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hd] using [subst_fillingValid,subst_compactActionData,subst_action,
    subst_entry,subst_diagram,subst_count,subst_radix,subst_pairT,subst_programData,subst_retainedFillingCount]
  rw [← GaussianRationalFubini.row_body_at]
  exact local_live_read _ _ _ _ _ hd hi

#print axioms local_tail
#print axioms local_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
