import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetExpansion

/-! To identify the transformed exponential it suffices to compare
polynomial coefficients only at the orders matching the chosen residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalJetExponential (series subst_series residue subst_residue args subst_args body_at summand
  multiply_zero_right)
open RationalArithmetic (select_zero select_one multiply)
open RationalAlgebra (multiply_commutative multiply_congr)
open TerminalJetChain (sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchesOrders (T : PTm 2) (p D I W A N k r H x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    residue (Syn.shift p) (Syn.shift D) (Syn.shift I) (var 0) ≐ Syn.shift r ⟶
    inst2 T (var 0) (Syn.shift x) ≐
      orderCoefficient (Syn.shift W) (Syn.shift A) (Syn.shift N) (Syn.shift k) (var 0))
ipra_subst matchesOrders [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_residue,subst_orderCoefficient]

theorem selected_term (p D I W A N k r h t : PTm n)
    (agree : Γ ⊢[PRAAx] residue p D I h ≐ r ⟶ t ≐ orderCoefficient W A N k h) :
    Γ ⊢[PRAAx] multiply t (orderWeight p D I r h) ≐ summand p D I W A N k r h := by
  ipra_cases (eq_or_ne (residue p D I h) r) as [yes,no] with [agree]
  · exact (multiply_congr (agree.impE yes) (.eqRefl _)).eqTrans (order_term _ _ _ _ _ _ _ _ _).eqSymm
  · refine (multiply_congr (.eqRefl _) (select_zero _ _ _ (eqb_of_ne no))).eqTrans ?_
    exact (multiply_zero_right _).eqTrans (select_zero _ _ _ (eqb_of_ne no)).eqSymm

theorem matched_series (T : PTm 2) (p D I r : PTm 1) (W A N k H x : PTm n)
    (matchH : Γ ⊢[PRAAx] matchesOrders T (inst1 p x) (inst1 D x) (inst1 I x) W A N k
      (inst1 r x) H x) :
    Γ ⊢[PRAAx] TerminalJetChain.pairing T (seriesOrders p D I r) H x ≐
      series (inst1 p x) (inst1 D x) (inst1 I x) W A N k (inst1 r x) H := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hh] using [subst_args,subst_inst1]
  rw [TerminalJetChain.multiply_at,series_orders_at]
  refine Prf.eqTrans ?_ (body_at _ _ _ _ _ _ _ _ _).eqSymm
  have eq := matchH.allOpen.wk.impE hh
  simp only [Syn.shift,subst_inst1] at eq
  exact selected_term _ _ _ _ _ _ _ _ _ _ eq

#print axioms selected_term
#print axioms matched_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
