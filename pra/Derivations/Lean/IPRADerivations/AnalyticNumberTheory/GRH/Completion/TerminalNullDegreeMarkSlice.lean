import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkRationalOrder

/-! Read the marked degree block of an arbitrary coefficient program.
For the exponential the same address selects every polynomial order. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (seriesCoefficients series_coefficients_at seriesMatrix series_matrix_at
  orderCoefficient)
open TerminalJetExponential (series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slice (F : PTm 2) (d U : PTm 1) : PTm 2 :=
  inst2 F (readIndex (inst1 d (var 1)) (inst1 U (var 1)) (var 0)) (var 1)

theorem slice_at (F : PTm 2) (d U : PTm 1) (i x : PTm n) :
    inst2 (slice F d U) i x = inst2 F (readIndex (inst1 d x) (inst1 U x) i) x := by
  rw [slice,inst2,subst_inst2]
  simp only [subst_readIndex,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

def sliceMatrix (A : PTm 3) (d U : PTm 1) : PTm 3 :=
  inst3 A (readIndex (inst1 d (var 2)) (inst1 U (var 2)) (var 0)) (var 1) (var 2)

theorem slice_matrix_at (A : PTm 3) (d U : PTm 1) (i h x : PTm n) :
    inst3 (sliceMatrix A d U) i h x =
      inst3 A (readIndex (inst1 d x) (inst1 U x) i) h x := by
  rw [sliceMatrix,inst3,subst_inst3]
  simp only [subst_readIndex,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

def orderFamily (W A N h : PTm 1) : PTm 2 :=
  inst3 (MinorSubst.seriesMatrix W A N) (var 0) (inst1 h (var 1)) (var 1)

theorem order_family_at (W A N h : PTm 1) (i x : PTm n) :
    inst2 (orderFamily W A N h) i x =
      orderCoefficient (inst1 W x) (inst1 A x) (inst1 N x) i (inst1 h x) := by
  unfold orderFamily
  rw [← series_matrix_at]
  simp only [inst2,subst_inst3,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem slice_order_at (W A N h d U i : PTm 1) :
    inst2 (slice (orderFamily W A N h) d U) i (var 0 : PTm 1) =
      orderCoefficient W A N (readIndex d U i) h := by
  simp only [slice_at,order_family_at,slot_inst]

theorem slice_series_at (p D I W A N r H d U i : PTm 1) :
    inst2 (slice (seriesCoefficients p D I W A N r H) d U) i (var 0 : PTm 1) =
      series p D I W A N (readIndex d U i) r H := by
  simp only [slice_at,series_coefficients_at,slot_inst]

#print axioms slice_at
#print axioms slice_matrix_at
#print axioms order_family_at
#print axioms slice_order_at
#print axioms slice_series_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
