import IPRADerivations.Foundations.ModelCriteria
import IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses

/-! Countable model criteria for RH, GRH and ERH.

Each sentence is a block of universal quantifiers over an equation, so
the model criterion for retained formulas applies to all three. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HypothesisModelDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open scoped Fm

export LeanProofs.IPRA.Foundations.ModelCriteria
  (derivable_iff derivable_iff_open countermodel)

theorem rh_retained : Retained RiemannIPRA.RH := .all (.qf trivial)

theorem grh_retained : Retained RiemannIPRA.GRH := .all (.all (.qf trivial))

theorem erh_retained : Retained RiemannIPRA.ERH := .all (.all (.all (.all (.all (.qf trivial)))))

theorem rh_iff_models :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.RH) ↔
      ∀ M : PRAModel, M.tm.Holds RiemannIPRA.RH Fin.elim0 :=
  derivable_iff rh_retained

/-- The GRH sentence is derivable in iPRA exactly when it holds in every countable model. -/
theorem grh_iff_models :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH) ↔
      ∀ M : PRAModel, M.tm.Holds RiemannIPRA.GRH Fin.elim0 :=
  derivable_iff grh_retained

/-- The ERH sentence is derivable in iPRA exactly when it holds in every countable model. -/
theorem erh_iff_models :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.ERH) ↔
      ∀ M : PRAModel, M.tm.Holds RiemannIPRA.ERH Fin.elim0 :=
  derivable_iff erh_retained

#print axioms rh_iff_models
#print axioms grh_iff_models
#print axioms erh_iff_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HypothesisModelDerivability
