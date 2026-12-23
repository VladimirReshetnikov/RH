import IPRADerivations.Algebra.FiniteSeries.MatrixRowProgram
import IPRADerivations.Algebra.FiniteSeries.EvaluationArgument
import IPRADerivations.Algebra.FiniteSeries.SumLinear

/-! # Moving a common multiplier into the rows of a matrix

Only the entries seen by the linear forms matter. The number
of rows and the truncation degree are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_form_action (q F R S N t C A B V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift C) (entry (Syn.shift A) (var 0)) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] jetAct q F R S N C (linearForm q F R S N t A V) ≐
      linearForm q F R S N t B V := by
  refine jet_sum_act formBody formBody _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_formData,pw]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (form_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (row.allOpen.wk.impE hi) (.eqRefl _)).eqTrans
    (form_at _ _ _ _ _ _ _ _).eqSymm

theorem matrix_product_rescale_of_rows (q F R S d L m C A B T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (wordLength (Syn.shift d) (Syn.shift L)) (Syn.shift C)
        (networkForm (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift d) (Syn.shift L) (Syn.shift A) (var 0)) ≐
        networkForm (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift d) (Syn.shift L) (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] matrixProduct q F R S d L m A (jetRescale q F R S (succ d) C T) ≐
      matrixProduct q F R S d L m B T := by
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_tripleData,subst_formData,subst_jetRescale,pw]
  refine (eval_form_body _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (eval_form_body _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine (eval_jet_rescale _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine eval_jet_congr _ _ _ _ _ _ ?_ (.eqRefl _)
  exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (matrix_row_at _ _ _ _ _ _ _ _)).eqTrans
    ((rows.allOpen.wk.impE hi).eqTrans (matrix_row_at _ _ _ _ _ _ _ _).eqSymm)

#print axioms linear_form_action
#print axioms matrix_product_rescale_of_rows

end LeanProofs.IPRA.Algebra.FiniteSeries
