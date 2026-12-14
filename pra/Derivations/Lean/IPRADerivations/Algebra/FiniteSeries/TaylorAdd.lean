import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum
import IPRADerivations.Algebra.FiniteSeries.IteratedProducts
import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation

/-! # Additivity in the coefficients of a finite Taylor evaluation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_at_add (f g h : PTm 2) (q F R S N m B x y z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 h (var 0) (Syn.shift z) ≐ coeffAdd (Syn.shift q) (Syn.shift F)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetAdd q F N (taylorAt f q F R S N m B x) (taylorAt g q F R S N m B y) ≐
      taylorAt h q F R S N m B z := by
  refine Prf.eqSymm (jet_sum_add (taylorBody f) (taylorBody g) (taylorBody h) _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq] using [subst_taylorData]
  refine (taylor_body_at h _ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (rows.allOpen.wk.impE hi) (.eqRefl _)).eqTrans ?_
  exact (jet_act_coeff_add _ _ _ _ _ _ _ _ hq).eqTrans (jet_add_congr _ _ _
    (taylor_body_at f _ _ _ _ _ _ _ _).eqSymm (taylor_body_at g _ _ _ _ _ _ _ _).eqSymm)

#print axioms taylor_at_add

end LeanProofs.IPRA.Algebra.FiniteSeries
