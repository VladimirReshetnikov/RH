import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Agreement
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Rational agreement on a bounded interval follows from testing
each named index, even if the point does not generate the model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)

theorem agreesAt_QF {n : ℕ} (p k x y : PTm n) : (agreesAt p k x y).QF :=
  sDivisible_QF _ _ _

theorem agreeing_terms_in_model {M : PRAModel} {x : M.V} (A B : PTm 2) (p k N y z : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      agreesAt p k (inst2 A i y) (inst2 B i z) ∈ theory M x) :
    Fm.all (lt (var 0) (Syn.shift N) ⟶
      agreesAt (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift y))
        (inst2 B (var 0) (Syn.shift z))) ∈ theory M x := by
  refine bounded M x _ (agreesAt_QF _ _ _ _) N ?_
  simpa only [subst_agreesAt, subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h

#print axioms agreesAt_QF
#print axioms agreeing_terms_in_model

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
