import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainBorderEstimate

/-! Exact change in charge when the final row u is removed from
selected columns. The difference is the row price times the number
of deleted boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalBorderingColumns (columnCount subst_columnCount heightAt removed shorterHeight removed_le_one
  shorter_height_balance)
open TerminalFillingKronecker (weightedLabels subst_weightedLabels weighted_labels_body_at)
open SourceCoefficientReductionPivotLayout (borderLayout subst_borderLayout border_column_at)
open TerminalFillingTraceLabelCounts (traceHeightSum forwardHeightBody full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_step (R Z k : PTm n) :
    Γ ⊢[PRAAx] weightedLabels labelWeight R Z (succ k) ≐
      weightedLabels labelWeight R Z k + entry Z (entry R k) := by
  refine (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ?_)
  refine (weighted_labels_body_at _ _ _ _).eqTrans ?_
  rw [label_at]
  exact .eqRefl _

theorem remove_term (R Z p w u j : PTm n)
    (hr : Γ ⊢[PRAAx] removed p w j ≐ one ⟶ entry R (shorterHeight p w j) ≐ u) :
    Γ ⊢[PRAAx] weightedLabels labelWeight R Z (heightAt p j) ≐
      weightedLabels labelWeight R Z (shorterHeight p w j) + removed p w j*entry Z u := by
  have balance := shorter_height_balance (Γ := Γ) p w j
  ipra_cases (zero_or_succ (removed p w j)) as [no,yes] with [hr,balance]
  · exact (congrAp2 _ (balance.eqSymm.eqTrans
      ((congrAdd (.eqRefl _) no).eqTrans (add_zero _))) (.eqRefl _)).eqTrans
      ((congrAdd (.eqRefl _) (mul_eq_zero_of_left no)).eqTrans (add_zero _)).eqSymm
  · have eq := le_antisymm (removed_le_one p w j)
      (le_congr (.eqRefl _) yes.eqSymm (Common.one_le_succ _))
    have h := balance.eqSymm.eqTrans ((congrAdd (.eqRefl _) eq).eqTrans (succ_eq_add_one _).eqSymm)
    refine (congrAp2 _ h (.eqRefl _)).eqTrans ((weighted_step _ _ _).eqTrans (congrAdd (.eqRefl _) ?_))
    exact (entry_congr (.eqRefl _) (hr.impE eq)).eqTrans
      ((congrMul eq (.eqRefl _)).eqTrans (one_mul _)).eqSymm

theorem column_sum (F R d N Z j : PTm n)
    (layout : Γ ⊢[PRAAx] pairedLayout F R d N) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst2 columnBody j (pairT (rowCharges Z N) F) ≐
      weightedLabels labelWeight (entry R j) Z (sndT (entry F j)) := by
  have c := paired_at _ _ _ _ _ layout hj
  exact (column_at _ _ _).eqTrans (paired_sum _ _ _ _ _ c.andE₁ c.andE₂)

theorem column_balance (F G R p w u N Z j : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) :
    Γ ⊢[PRAAx] inst2 columnBody j (pairT (rowCharges Z N) F) + sndT (entry G j)*entry Z u ≐
      inst2 columnBody j (pairT (rowCharges Z N) G) + sndT (entry F j)*entry Z u := by
  have c := border_column_at _ _ _ _ _ _ _ _ layout hj
  have par := column_sum _ _ _ _ Z _ (parent_layout _ _ _ _ _ _ _ _ layout (le_refl _)) hj
  have sub := column_sum _ _ _ _ Z _ (child_layout _ _ _ _ _ _ _ _ layout (le_refl _)) hj
  have red := remove_term (entry R j) Z p w u j c.andE₁.andE₂.andE₂.andE₂.andE₂
  ipra_rw [par,sub,c.andE₁.andE₁,c.andE₂.andE₁,red] using [subst_weightedLabels]
  ipra_lc 𝔞 (entry Z u)*natEq (shorter_height_balance (Γ := Γ) p w j)

#print axioms weighted_step
#print axioms remove_term
#print axioms column_sum
#print axioms column_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
