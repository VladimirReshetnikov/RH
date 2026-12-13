import IPRADerivations.Foundations.ModelCompleteness
import IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses

/-! Derivability in iPRA and truth in every countable model, for retained sentences.

`Foundations.ModelCompleteness.pra_of_models` derives a retained sentence
from its truth in every countable model of the axioms; `PRAModel.sound`
is the converse. Together they are an equivalence, stated here once for
every retained sentence and sequent, and then for the three sentences
`RiemannIPRA.RH`, `RiemannIPRA.GRH` and `RiemannIPRA.ERH`.

* `derivable_iff`, `derivable_iff_open`: a retained sentence, or a
  sequent of retained formulas, is derivable exactly when it holds in
  every countable model.
* `rh_retained`, `grh_retained`, `erh_retained`: the three sentences are
  retained: each is a block of universal quantifiers over an equation.
* `rh_iff_models`, `grh_iff_models`, `erh_iff_models`: the three
  equivalences.
* `countermodel`: a retained sentence that is not derivable fails in
  some countable model.

`OrdinaryModelDerivability` has the statement for RH together with the
form that separates the standard model. `TerminalModelScalar` states
the sufficient direction for the three sentences in a module that rests
on about three thousand others; this module rests on fewer than thirty.

No analytic statement is proved here, and neither side of any of these
equivalences is proved. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HypothesisModelDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel pra_of_models pra_of_models_open)
open scoped Fm

/-- A retained sentence is derivable in iPRA exactly when it holds in every countable model of the
axioms: soundness one way, the completeness theorem the other. -/
theorem derivable_iff {φ : Fm PTm 0} (r : Retained φ) :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] φ) ↔ ∀ M : PRAModel, M.tm.Holds φ Fin.elim0 :=
  ⟨fun h M => M.sound h Fin.elim0 (fun _ hm => nomatch hm), pra_of_models r⟩

/-- The same for a sequent of retained formulas with free variables. -/
theorem derivable_iff_open {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n}
    (rΓ : ∀ ψ ∈ Γ, Retained ψ) (rφ : Retained φ) :
    (Γ ⊢[PRAAx] φ) ↔
      ∀ (M : PRAModel) (e : Fin n → M.V), (∀ ψ ∈ Γ, M.tm.Holds ψ e) → M.tm.Holds φ e :=
  ⟨fun h M e hΓ => M.sound h e hΓ, pra_of_models_open rΓ rφ⟩

/-- A retained sentence that is not derivable fails in some countable model. -/
theorem countermodel {φ : Fm PTm 0} (r : Retained φ)
    (h : ¬(([] : List (Fm PTm 0)) ⊢[PRAAx] φ)) : ∃ M : PRAModel, ¬M.tm.Holds φ Fin.elim0 := by
  by_contra none
  refine h ((derivable_iff r).mpr fun M => ?_)
  by_contra fails
  exact none ⟨M, fails⟩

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

#print axioms derivable_iff
#print axioms derivable_iff_open
#print axioms grh_iff_models
#print axioms erh_iff_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HypothesisModelDerivability
