import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainRemoval

/-! Aggregate the exact charge change over any prefix of a bordering
layout. No independent comparison of the homogeneous degrees is needed. -/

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
open TerminalBorderingColumns (columnCount subst_columnCount)
open SourceCoefficientReductionPivotLayout (borderLayout subst_borderLayout)
open TerminalFillingTraceLabelCounts (traceHeightSum forwardHeightBody full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxCount (F d : PTm n) := ap2 (sumF forwardHeightBody) d F
ipra_subst boxCount

theorem box_step (F d : PTm n) :
    Γ ⊢[PRAAx] boxCount F (succ d) ≐ boxCount F d + sndT (entry F d) := by
  refine (sum_succ' _ _ _).eqTrans ?_
  simp only [forwardHeightBody,inst2,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem filling_step (C F d : PTm n) :
    Γ ⊢[PRAAx] fillingCharge C F (succ d) ≐
      fillingCharge C F d + inst2 columnBody d (pairT C F) := sum_succ' _ _ _

theorem prefix_balance (F G R p w u N Z d : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] fillingCharge (rowCharges Z N) F d + boxCount G d * entry Z u ≐
      fillingCharge (rowCharges Z N) G d + boxCount F d * entry Z u := by
  ipra_induct_upto d using [subst_boxCount,subst_fillingCharge,subst_entry,subst_rowCharges]
  · unfold boxCount fillingCharge
    ipra_rw [sum_zero,sum_zero,sum_zero,sum_zero]
  · ipra_step [ih,hi] with [layout,hd] using [subst_boxCount,subst_fillingCharge,subst_entry,
      subst_rowCharges,subst_borderLayout,subst_columnCount]
    ipra_rw [box_step,box_step,filling_step,filling_step]
    have e := column_balance _ _ _ _ _ _ _ (Syn.shift Z) _ layout (le_trans hi hd)
    simp only [Syn.shift] at e
    ipra_lc natEq ih + natEq e

theorem filling_balance (F G R p w u N Z d : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] fillingCharge (rowCharges Z N) F d + traceHeightSum G d d * entry Z u ≐
      fillingCharge (rowCharges Z N) G d + traceHeightSum F d d * entry Z u := by
  ipra_rw [full_trace_height_sum G d,full_trace_height_sum F d]
  exact prefix_balance _ _ _ _ _ _ _ _ _ layout hd

theorem free_removal (F G R p w u N Z d : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout F G R p w u N)
    (hd : Γ ⊢[PRAAx] le d (columnCount p)) (hz : Γ ⊢[PRAAx] entry Z u ≐ zero) :
    Γ ⊢[PRAAx] fillingCharge (rowCharges Z N) F d ≐ fillingCharge (rowCharges Z N) G d := by
  have e := filling_balance _ _ _ _ _ _ _ Z _ layout hd
  ipra_lc natEq e + 𝔞 (traceHeightSum F d d)*natEq hz - 𝔞 (traceHeightSum G d d)*natEq hz

#print axioms box_step
#print axioms prefix_balance
#print axioms filling_balance
#print axioms free_removal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
