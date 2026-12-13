import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetOrders

/-! The full source coefficient table is the action of the polynomial
coefficient matrix on the common sequence of exponential weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalJetExponential (series subst_series body_at subst_args)
open TerminalJetChain (second second_at sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seriesCoefficients (p D I W A N r H : PTm 1) : PTm 2 :=
  let y := var 1
  series (inst1 p y) (inst1 D y) (inst1 I y) (inst1 W y) (inst1 A y) (inst1 N y)
    (var 0) (inst1 r y) (inst1 H y)

theorem series_coefficients_at (p D I W A N r H : PTm 1) (j y : PTm n) :
    inst2 (seriesCoefficients p D I W A N r H) j y =
      series (inst1 p y) (inst1 D y) (inst1 I y) (inst1 W y) (inst1 A y) (inst1 N y)
        j (inst1 r y) (inst1 H y) := by
  simp only [seriesCoefficients,inst2,subst_series,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem series_row (p D I W A N r H : PTm 1) (j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (seriesCoefficients p D I W A N r H) j y ≐
      RationalFiniteFubini.row (second (seriesOrders p D I r) (seriesMatrix W A N)) j (inst1 H y) y := by
  rw [series_coefficients_at]
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hh] using [subst_pairT,subst_inst1,subst_args]
  rw [← GaussianRationalFubini.row_body_at]
  refine (body_at _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (GaussianRationalFubini.row_entry _ _ _ _).eqSymm)
  rw [second_at,series_orders_at,series_matrix_at]
  exact order_term _ _ _ _ _ _ _ _ _

#print axioms series_coefficients_at
#print axioms series_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
