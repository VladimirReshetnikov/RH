import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkAdjoint

/-! Each column of the marked coefficient matrix is the original
direction pullback applied to one marked polynomial power. Summing
these equalities requires only the orders of the selected residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetChain (pairing sum_eq first_at multiply_at)
open TerminalJetExponential (series residue)
open MinorSubst (directionWeights volume sourcePullback series_matrix_at seriesCoefficients
  orderCoefficient orders_match matched_series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem order_column_pairing (R : PTm 2) (W A N d U J h : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] inst2 (orderColumns R W A N d U J) (inst1 h y) y ≐
      TerminalJetChain.pairing R (slice (orderFamily W A N h) d U) (inst1 J y) y := by
  rw [order_columns_at]
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at,multiply_at]
  refine (GaussianRationalFubini.column_entry _ _ _ _).eqTrans ?_
  rw [first_at,slice_matrix_at,series_matrix_at,slice_at,order_family_at]
  exact .eqRefl _

theorem source_order_column {Δ : List (Fm PTm 1)}
    (Y G C m Q b d i W A N J h : PTm 1) :
    let U := volume Q b m
    let R := directionWeights Y G C m Q b d i
    Δ ⊢[PRAAx] inst2 (orderColumns R W A N d U J) h (var 0) ≐
      sourcePullback Y G C m Q b d i (slice (orderFamily W A N h) d U) J := by
  intro U R
  have eq := order_column_pairing (Γ := Δ) R W A N d U J h (var 0 : PTm 1)
  simp only [slot_inst] at eq
  exact eq

variable {M : PRAModel} {x : M.V}

theorem source_slice_series (g : Generated M x) (Y G C m Q b d i p D I W A N r H J V X E k : PTm 1)
    (orders : ∀ h : PTm 1, lt h H ∈ theory M x → (residue p D I h ≐ r) ∈ theory M x →
      (sourcePullback Y G C m Q b d i (slice (orderFamily W A N h) d (volume Q b m)) J ≐
        orderCoefficient V X E k h) ∈ theory M x) :
    (sourcePullback Y G C m Q b d i (slice (seriesCoefficients p D I W A N r H) d (volume Q b m)) J ≐
      series p D I V X E k r H) ∈ theory M x := by
  let R := directionWeights Y G C m Q b d i
  let T := orderColumns R W A N d (volume Q b m) J
  have nil : Uses (theory M x) [] := by simp [Uses]
  have matchH := orders_match g T p D I V X E k r H (by
    intro h hh hr
    have ctx := prepend (orders h hh hr) nil
    exact close (maximal M x) ctx ((source_order_column Y G C m Q b d i W A N J h).eqTrans (item ctx 0)))
  have ctx := prepend matchH nil
  apply close (maximal M x) ctx
  have e := matched_series (Γ := _) T p D I r V X E k H (var 0 : PTm 1)
    (by simp only [slot_inst]; exact item ctx 0)
  simp only [slot_inst] at e
  exact (source_slice_expansion Y G C m Q b d i p D I W A N r H J).eqTrans e

#print axioms order_column_pairing
#print axioms source_order_column
#print axioms source_slice_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
