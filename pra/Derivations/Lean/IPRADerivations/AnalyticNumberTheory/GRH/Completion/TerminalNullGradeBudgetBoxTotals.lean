import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetWeights

/-! # The degree is the first moment of the observed histogram

Give each ordinal in a column unit price. The grade calculation
then measures exactly the factor height. The same calculation,
regrouped by the actual selector multiplicities, measures the sum
of heights times counts. No assertion of coefficient support or
choice of a retained monomial is required. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.Table (cell table subst_table table_lookup)
open MinorSource (records degree)
open MinorAxis (setup)
open MinorBudget (counts)
open TerminalFillingTraceLabelCounts (traceHeightSum forwardHeightBody full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For every site and height the ordinal prices are all one. -/
def unitRows (Q N : PTm n) := table (var 2) Q N (units N)
ipra_subst unitRows [subst_table,subst_units]

theorem unit_price (Q N s h : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] weight (cell (unitRows Q N) s h) h ≐ h := by
  have e : Γ ⊢[PRAAx] cell (unitRows Q N) s h ≐ units N := by
    refine (table_lookup (var 2) Q N (units N) s h hs hh).eqTrans ?_
    simp only [Syn.subst_var,Matrix.cons_val_two]
    exact .eqRefl _
  ipra_rw [e] using [subst_weight]
  refine (SumTactics.sum_const_of weightBody h one (units N) ?_).eqTrans (Common.mul_one_right _)
  ipra_enter [hi] with [hh] using [subst_units]
  rw [weight_at]
  exact units_at _ _ (lt_of_lt_of_le hi (le_of_lt hh))

theorem unit_sum_at (Q N s h : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] cell (sums (unitRows Q N) Q N) s h ≐ h :=
  (sums_at _ _ _ _ _ hs hh).eqTrans (unit_price _ _ _ _ hs hh)

theorem unit_trace (Q b N S V r : PTm n) (hb : Γ ⊢[PRAAx] le b N)
    (layout : Γ ⊢[PRAAx] slotLayout Q b S V r) :
    Γ ⊢[PRAAx] total (unitRows Q N) zero one zero S V r ≐ traceHeightSum V r r := by
  refine Prf.eqTrans ?_ (full_trace_height_sum V r).eqSymm
  apply sum_congr_bounded
  ipra_enter [hj] with [hb] using [subst_columnData,subst_unitRows]
  have fit := layout.allOpen.wk.impE hj
  refine (column_at _ _ _ _ _ _ _).eqTrans ?_
  simp only [forwardHeightBody,inst2,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold columnPrice
  ipra_rw [one_mul,zero_mul,add_zero]
  exact unit_price _ _ _ _ fit.andE₁ (lt_of_lt_of_le fit.andE₂.andE₁ hb)

def boxMass (K Q N : PTm n) := weighted (sums (unitRows Q N) Q N) K Q N
ipra_subst boxMass [subst_weighted,subst_sums,subst_unitRows]

theorem degree_counts (D E V G C m Q b N : PTm n)
    (hb : Γ ⊢[PRAAx] le b N) (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q) :
    Γ ⊢[PRAAx] degree (records D E V G C m Q b) D Q ≐ boxMass (counts D V Q N) Q N := by
  let T := records D E V G C m Q b
  have layout := MinorSource.coherent_layout T D zero Q _ G C m b shape
    (MinorSource.addressed_coherent T D zero Q G C m b (MinorSource.records_addressed _ _ _ _ _ _ _ _))
  have stack := stack_total (unitRows Q N) zero one zero D E V G C m Q b N Q hb shape (le_refl _)
  unfold bill at stack
  ipra_rw [one_mul,zero_mul,add_zero] at stack
  exact (unit_trace Q b N _ _ _ hb layout).eqSymm.eqTrans
    (stack.eqTrans (regroup_cost _ _ _ _ _ _ _ _ _ _ hb shape))

#print axioms unit_price
#print axioms unit_sum_at
#print axioms unit_trace
#print axioms degree_counts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
