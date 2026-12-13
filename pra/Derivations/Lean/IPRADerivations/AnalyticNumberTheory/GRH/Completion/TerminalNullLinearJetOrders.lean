import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetComparison

/-! Separate the scalar and residue selection at exponential order h
from the coefficient of the polynomial W times A to that power. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalJetExponential (scalar subst_scalar residue subst_residue series subst_series
  summand summandBody args body_at multiply_zero_right)
open RationalArithmetic (select subst_select select_zero select_one multiply)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient)
open RationalAlgebra (multiply_commutative multiply_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderWeight (p D I r h : PTm n) :=
  select (eqb (residue p D I h) r) scalarZero (scalar p D I h)
ipra_subst orderWeight [select,subst_residue,subst_scalar,subst_scalarZero]

def orderCoefficient (W A N j h : PTm n) :=
  coefficient W (power A N h) (h*N) (succ N) j
ipra_subst orderCoefficient [subst_coefficient,subst_power]

theorem order_term (p D I W A N j r h : PTm n) :
    Γ ⊢[PRAAx] summand p D I W A N j r h ≐
      multiply (orderCoefficient W A N j h) (orderWeight p D I r h) := by
  ipra_cases (eq_or_ne (residue p D I h) r) as [yes,no]
  · refine (select_one _ _ _ (eqb_of_eq yes)).eqTrans ?_
    exact (multiply_commutative _ _).eqTrans
      (multiply_congr (.eqRefl _) (select_one _ _ _ (eqb_of_eq yes)).eqSymm)
  · refine (select_zero _ _ _ (eqb_of_ne no)).eqTrans ?_
    exact (multiply_zero_right _).eqSymm.eqTrans
      (multiply_congr (.eqRefl _) (select_zero _ _ _ (eqb_of_ne no)).eqSymm)

def seriesOrders (p D I r : PTm 1) : PTm 2 :=
  let y := var 1
  orderWeight (inst1 p y) (inst1 D y) (inst1 I y) (inst1 r y) (var 0)

def seriesMatrix (W A N : PTm 1) : PTm 3 :=
  let y := var 2
  orderCoefficient (inst1 W y) (inst1 A y) (inst1 N y) (var 0) (var 1)

theorem series_orders_at (p D I r : PTm 1) (h y : PTm n) :
    inst2 (seriesOrders p D I r) h y = orderWeight (inst1 p y) (inst1 D y) (inst1 I y) (inst1 r y) h := by
  simp only [seriesOrders,inst2,subst_orderWeight,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem series_matrix_at (W A N : PTm 1) (j h y : PTm n) :
    inst3 (seriesMatrix W A N) j h y = orderCoefficient (inst1 W y) (inst1 A y) (inst1 N y) j h := by
  simp only [seriesMatrix,inst3,subst_orderCoefficient,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

#print axioms order_term
#print axioms series_orders_at
#print axioms series_matrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
