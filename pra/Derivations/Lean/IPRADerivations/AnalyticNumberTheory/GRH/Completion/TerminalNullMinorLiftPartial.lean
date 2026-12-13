import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftRow

/-! The complete tuple expansion recovers one product of coordinates
at full precision. The grid and its length are uniform over padded words. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalFubini (rowSumBody row_sum_at rowBody row_entry columnBody column_entry
  columnSumBody column_sum_at columnFirst rowFirst row column fubini subst_column subst_row)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiplyBody multiply_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem agrees_row (p F H J c D B v Q w s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    let U := bound D B F Q
    Γ ⊢[PRAAx] qAgrees p (succ H)
      (inst2 (visibleNat wordWeightBody) s (pairT F (pairT (table p F H J c D B v Q) w)))
      (inst2 (rowSumBody combinedBody) s (pairT (succ U) (data p J c F w U D B v))) := by
  intro U
  have hW : Γ ⊢[PRAAx] le one (siteWeight p J c s) :=
    pw_one_le (le_trans Common.one_le_two hp.andE₁) _
  exact q_agree_congr (visible_word_at _ _ _ _).eqSymm
    ((grid_read p J c F w U D B v s (degree_bound D B F Q v s hB hs)
      (quotient_bound D B F Q w s _ hF hW)).eqTrans (row_sum_at _ _ _ _).eqSymm)
    (coordinate _ _ _ _ _ _ _ _ _ _ _ hp hs (tuple_digit_bound F w s hF))

theorem weight_tuple (p F H J c D B v Q w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hB : Γ ⊢[PRAAx] le one B) :
    let U := bound D B F Q
    Γ ⊢[PRAAx] qAgrees p (succ H) (visibleNat (wordWeight F (table p F H J c D B v Q) Q w))
      (GaussianRationalTupleExpansion.tupleSum combinedBody (succ U) Q (data p J c F w U D B v)) := by
  intro U
  refine q_agree_congr (visible_product wordWeightBody _ _).eqSymm (expansion_total _ _ _ _) ?_
  refine q_agree_product (visibleNat wordWeightBody) (rowSumBody combinedBody) p (succ H) Q
    (pairT F (pairT (table p F H J c D B v Q) w))
    (pairT (succ U) (data p J c F w U D B v)) hp ?_ ?_
  · ipra_enter [_hs] with [hp] using [subst_prime]
    simp only [inst2,subst_visibleNat]
    exact visible_integral _ _ hp
  · unfold U
    ipra_enter [hs] with [hp,hF,hB] using [subst_prime,subst_table,subst_pairT,subst_data,subst_bound]
    rw [← GaussianRationalFubini.row_sum_body_at]
    exact agrees_row _ _ _ _ _ _ _ _ _ _ _ hp hF hB hs

#print axioms agrees_row
#print axioms weight_tuple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
