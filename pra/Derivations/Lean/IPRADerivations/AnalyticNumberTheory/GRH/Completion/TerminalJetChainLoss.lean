import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainBalance

/-! A shortened filling pays no more than its parent, and the saving
is the price at the deleted row times the actual box-count loss. -/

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
open TerminalBorderingColumns (columnCount subst_columnCount shorter_height_balance)
open SourceCoefficientReductionPivotLayout (borderLayout subst_borderLayout border_column_at)
open TerminalFillingTraceLabelCounts (traceHeightSum forwardHeightBody full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem child_boxes (F G R p w u N d : PTm n) (layout : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] le (traceHeightSum G d d) (traceHeightSum F d d) := by
  refine le_congr (full_trace_height_sum _ _).eqSymm (full_trace_height_sum _ _).eqSymm
    (sum_le_params _ _ _ _ _ ?_)
  ipra_enter [hj] with [layout,hd] using [subst_borderLayout,subst_columnCount]
  have c := border_column_at _ _ _ _ _ _ _ _ layout (lt_of_lt_of_le hj hd)
  simp only [forwardHeightBody,inst2,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact le_congr c.andE₂.andE₁.eqSymm
    ((shorter_height_balance _ _ _).eqTrans c.andE₁.andE₁.eqSymm) (le_add_right _ _)

theorem parent_charge (F G R p w u N Z d : PTm n) (layout : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] fillingCharge (rowCharges Z N) F d ≐ fillingCharge (rowCharges Z N) G d +
      monus (traceHeightSum F d d) (traceHeightSum G d d)*entry Z u := by
  have b := eq_add_of_le (child_boxes _ _ _ _ _ _ _ _ layout hd)
  have e := filling_balance _ _ _ _ _ _ _ Z _ layout hd
  ipra_lc natEq e + 𝔞 (entry Z u)*natEq b

theorem child_charge (F G R p w u N Z d : PTm n) (layout : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] le (fillingCharge (rowCharges Z N) G d) (fillingCharge (rowCharges Z N) F d) :=
  le_congr (.eqRefl _) (parent_charge _ _ _ _ _ _ _ _ _ layout hd).eqSymm (le_add_right _ _)

#print axioms child_boxes
#print axioms parent_charge
#print axioms child_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
