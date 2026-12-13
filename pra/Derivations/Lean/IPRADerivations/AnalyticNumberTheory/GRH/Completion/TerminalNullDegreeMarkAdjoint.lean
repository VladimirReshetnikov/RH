import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkSlice

/-! Move a marked exponential coefficient through a finite linear functional.
The resulting sum uses the original residue selector and one marked
polynomial column for each order. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalJetExponential (body_at subst_args)
open TerminalJetChain (second second_at first adjoint pulls pushes sum_eq pairing)
open MinorSubst (seriesCoefficients series_coefficients_at seriesOrders series_orders_at series_matrix_at
  order_term sourcePullback directionWeights volume)
open RationalFiniteFubini (subst_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderColumns (R : PTm 2) (W A N d U J : PTm 1) : PTm 2 :=
  RationalFiniteFubini.column (first R (sliceMatrix (MinorSubst.seriesMatrix W A N) d U))
    (var 0) (inst1 J (var 1)) (var 1)

theorem order_columns_at (R : PTm 2) (W A N d U J : PTm 1) (h y : PTm n) :
    inst2 (orderColumns R W A N d U J) h y =
      RationalFiniteFubini.column (first R (sliceMatrix (MinorSubst.seriesMatrix W A N) d U))
        h (inst1 J y) y := by
  simp only [orderColumns,inst2,subst_column,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem slice_row (p D I W A N r H d U : PTm 1) (j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (slice (seriesCoefficients p D I W A N r H) d U) j y ≐
      RationalFiniteFubini.row (second (seriesOrders p D I r)
        (sliceMatrix (MinorSubst.seriesMatrix W A N) d U)) j (inst1 H y) y := by
  rw [slice_at,series_coefficients_at]
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hh] using [subst_pairT,subst_inst1,subst_args,subst_readIndex]
  rw [← GaussianRationalFubini.row_body_at]
  refine (body_at _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (GaussianRationalFubini.row_entry _ _ _ _).eqSymm)
  rw [second_at,series_orders_at,slice_matrix_at,series_matrix_at]
  exact order_term _ _ _ _ _ _ _ _ _

theorem slice_expansion (R : PTm 2) (p D I W A N r H d U J : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] TerminalJetChain.pairing R (slice (seriesCoefficients p D I W A N r H) d U) (inst1 J y) y ≐
      TerminalJetChain.pairing (orderColumns R W A N d U J) (seriesOrders p D I r) (inst1 H y) y := by
  refine adjoint R (seriesOrders p D I r) (sliceMatrix (MinorSubst.seriesMatrix W A N) d U)
    _ _ _ _ _ ?_ ?_
  · unfold pulls
    ipra_enter [_hj] using [subst_inst1]
    exact slice_row _ _ _ _ _ _ _ _ _ _ _ _
  · unfold pushes
    ipra_enter [_hh] using [subst_inst1]
    rw [order_columns_at]
    exact .eqRefl _

theorem source_slice_expansion {Δ : List (Fm PTm 1)}
    (Y G C m Q b d i p D I W A N r H J : PTm 1) :
    let U := volume Q b m
    let R := directionWeights Y G C m Q b d i
    Δ ⊢[PRAAx] sourcePullback Y G C m Q b d i (slice (seriesCoefficients p D I W A N r H) d U) J ≐
      TerminalJetChain.pairing (orderColumns R W A N d U J) (seriesOrders p D I r) H (var 0) := by
  intro U R
  have e := slice_expansion (Γ := Δ) R p D I W A N r H d U J (var 0 : PTm 1)
  simp only [slot_inst] at e
  exact e

#print axioms order_columns_at
#print axioms slice_row
#print axioms slice_expansion
#print axioms source_slice_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
