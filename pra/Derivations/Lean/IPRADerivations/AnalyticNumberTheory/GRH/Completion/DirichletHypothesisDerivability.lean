import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HypothesisModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SemanticEquivalenceOrdinary

/-!
# The judgment for `RiemannIPRA.GRH` in terms of the usual Dirichlet GRH

`OrdinaryHypothesisDerivability` describes the judgment for the RH sentence as the Riemann
hypothesis together with a condition at nonstandard elements. This module states the same for the
GRH sentence, which has two quantified variables, the degree offset `d` and the cutoff offset `t`.

* `matrix₂`: the matrix of the sentence, with `d` as variable one and `t` as variable zero.
* `holds_at`: in a model of the sentence the matrix holds at every pair of elements.
* `holds_at_numerals`: if the sentence is true in the standard natural numbers, the matrix holds
  at every pair of numerals of every countable model.
* `derivable_iff_nonstandard`: the sentence is derivable in iPRA exactly when it is true in the
  standard natural numbers and its matrix holds at every pair with at least one nonstandard
  component, in every countable model. The sufficient direction is
  `TerminalModelScalar.grh_of_nonstandard_models`; it is proved again here so that this module does
  not rest on that one.
* `derivable_iff_usualDirichletGRH`: the same with the first part replaced by the usual Dirichlet
  GRH, by `SemanticForward.literal_grh_iff_dirichlet_grh`.

Neither side of either equivalence is proved.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletHypothesisDerivability

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (naturalTerms naturalTerms_sound grh_reading holds_atom)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (prove_eq_at_numerals)
open HypothesisModelDerivability (grh_iff_models)
open scoped Fm

/-- The matrix of the GRH sentence: the degree offset is variable one, the cutoff offset variable
zero. -/
def matrix₂ : Fm PTm 2 :=
  RHHierarchy.atom RiemannIPRA.excess (Syn.var 1) PTm.zero PTm.zero (PTm.succ PTm.zero) (Syn.var 0)

theorem grh_eq : RiemannIPRA.GRH = Fm.all (Fm.all matrix₂) := rfl

/-- In a model of the sentence the matrix holds at every pair of elements. -/
theorem holds_at (M : PRAModel) (h : M.tm.Holds RiemannIPRA.GRH Fin.elim0) (d t : M.V) :
    M.tm.Holds matrix₂ ![t, d] := by
  have all : ∀ a b : M.V, M.tm.Holds matrix₂ (Fin.cases b (Fin.cases a Fin.elim0)) := h
  have e : (Fin.cases t (Fin.cases d Fin.elim0) : Fin 2 → M.V) = ![t, d] := by
    funext i; fin_cases i <;> rfl
  rw [← e]
  exact all d t

/-- If the sentence is true in the standard natural numbers, its matrix holds at every pair of
numerals of every countable model: each such instance has a closed derivation. -/
theorem holds_at_numerals (truth : naturalTerms.Holds RiemannIPRA.GRH Fin.elim0) (M : PRAModel)
    (d₀ t₀ : ℕ) : M.tm.Holds matrix₂ ![M.numVal t₀, M.numVal d₀] := by
  let lhs : PTm 2 :=
    PTm.app RiemannIPRA.excess
      (Fin.cases (Syn.var 1) (Fin.cases PTm.zero (Fin.cases PTm.zero
        (Fin.cases (PTm.succ PTm.zero) (fun _ => Syn.var 0)))))
  have heq : RiemannIPRA.termValue lhs ![t₀, d₀] =
      RiemannIPRA.termValue (PTm.zero : PTm 2) ![t₀, d₀] :=
    (holds_atom RiemannIPRA.excess (Syn.var 1) PTm.zero PTm.zero (PTm.succ PTm.zero)
      (Syn.var 0) ![t₀, d₀]).mpr (grh_reading.1 truth d₀ t₀)
  have hprf := prove_eq_at_numerals lhs PTm.zero ![t₀, d₀] heq
  have hsound := M.sound (a := matrix₂.subst (fun i : Fin 2 => num ((![t₀, d₀] : Fin 2 → ℕ) i)))
    hprf Fin.elim0 (fun _ hm => nomatch hm)
  rw [M.tm.holds_subst] at hsound
  have hvec : (fun i : Fin 2 => M.tm.eval (num ((![t₀, d₀] : Fin 2 → ℕ) i)) Fin.elim0) =
      ![M.numVal t₀, M.numVal d₀] := by
    funext i; fin_cases i <;> rfl
  rwa [hvec] at hsound

/-- The GRH sentence is derivable in iPRA exactly when it is true in the standard natural numbers
and its matrix holds at every pair of elements of a countable model of which at least one is
nonstandard. -/
theorem derivable_iff_nonstandard :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH) ↔
      (naturalTerms.Holds RiemannIPRA.GRH Fin.elim0 ∧
        ∀ (M : PRAModel) (d t : M.V), (M.Nonstandard d ∨ M.Nonstandard t) →
          M.tm.Holds matrix₂ ![t, d]) := by
  constructor
  · intro h
    exact ⟨naturalTerms_sound h Fin.elim0 (fun _ hB => nomatch hB),
      fun M d t _ => holds_at M (grh_iff_models.1 h M) d t⟩
  · rintro ⟨truth, non⟩
    refine grh_iff_models.2 fun M d t => ?_
    change M.tm.Holds matrix₂ (Fin.cases t (Fin.cases d Fin.elim0))
    have he : (Fin.cases t (Fin.cases d Fin.elim0) : Fin 2 → M.V) = ![t, d] := by
      funext i; fin_cases i <;> rfl
    rw [he]
    rcases M.standard_or_nonstandard d with ⟨d₀, rfl⟩ | hd
    · rcases M.standard_or_nonstandard t with ⟨t₀, rfl⟩ | ht
      · exact holds_at_numerals truth M d₀ t₀
      · exact non M _ t (Or.inr ht)
    · exact non M d t (Or.inl hd)

/-- The GRH sentence is derivable in iPRA exactly when the usual Dirichlet GRH holds and the matrix
of the sentence holds at every pair of elements of a countable model of which at least one is
nonstandard. -/
theorem derivable_iff_usualDirichletGRH :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH) ↔
      (SemanticConverse.UsualDirichletGRH ∧
        ∀ (M : PRAModel) (d t : M.V), (M.Nonstandard d ∨ M.Nonstandard t) →
          M.tm.Holds matrix₂ ![t, d]) := by
  rw [derivable_iff_nonstandard, SemanticForward.literal_grh_iff_dirichlet_grh]

#print axioms derivable_iff_nonstandard
#print axioms derivable_iff_usualDirichletGRH

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DirichletHypothesisDerivability
