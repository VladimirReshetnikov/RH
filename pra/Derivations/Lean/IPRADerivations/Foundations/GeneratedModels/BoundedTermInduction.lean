import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Induction on named terms with bounded tests

Use Boolean reflection for the induction formula and bounded search for
the first failed instance. The point need not generate the model. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Foundations.GeneratedModels.TermHull

open_ipra
open ModelCompleteness (PRAModel)
open BoundedSyntax (BFm formula bit bit_subst bit_zero_iff bounded_reflection)
open LeanProofs.IPRA.Search.Finite (mu search_spec applyBody)

variable {M : PRAModel} {x : M.V} {φ : Fm PTm 2} {P : PTm 1 → Prop}

private theorem instance_iff {A : BFm 2}
    (eq : ∀ (D : PRAModel) (e : Fin 2 → D.V), D.tm.Holds (formula A) e ↔ D.tm.Holds φ e)
    (i : PTm 1) :
    (formula A).subst (Syn.inst i) ∈ theory M x ↔ φ.subst (Syn.inst i) ∈ theory M x := by
  change M.tm.Holds _ ![x] ↔ M.tm.Holds _ ![x]
  rw [M.tm.holds_subst,M.tm.holds_subst,eq M]

theorem bounded_induction (N : PTm 1) (q : BoundedTest φ)
    (read : ∀ i, φ.subst (Syn.inst i) ∈ theory M x ↔ P i)
    (base : P zero) (step : ∀ i, lt i N ∈ theory M x → P i → P (succ i)) : P N := by
  obtain ⟨A,eq⟩ := q
  let ψ := le (var 0) (Syn.shift N) ⟶ (bit A var ≐ one)
  have check (i : PTm 1) : ψ.subst (Syn.inst i) ∈ theory M x ↔
      (le i N ∈ theory M x → P i) := by
    simp only [ψ,Fm.subst_imp,subst_le,Syn.subst_inst_shift,Fm.subst_eq,bit_subst,
      Syn.subst_var,Syn.inst_zero,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,mem_imp_iff]
    exact imp_congr Iff.rfl ((mem_iff_iff.mp (of_derivation .nil (bounded_reflection A (Syn.inst i)))).trans
      ((instance_iff eq i).trans (read i)))
  have all := term_induction M x ψ ⟨trivial,trivial⟩ ((check zero).mpr fun _ => base) (by
    intro i h
    refine (check _).mpr fun hi => step i hi ((check i).mp h ?_)
    exact ipra_fact [hi] => le_of_lt (a := i) hi) N
  exact (check N).mp all (of_derivation .nil (le_refl N))

/-- Induct on all smaller named terms, even when N is nonstandard. -/
theorem strong_bounded_induction (N : PTm 1) (q : BoundedTest φ)
    (read : ∀ i, φ.subst (Syn.inst i) ∈ theory M x ↔ P i)
    (step : ∀ i, lt i N ∈ theory M x → (∀ j, lt j i ∈ theory M x → P j) → P i) :
    ∀ i, lt i N ∈ theory M x → P i := by
  obtain ⟨A,eq⟩ := q
  have test (i : PTm 1) := (instance_iff eq i).trans (read i)
  let i := mu (bit A var) N var
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil
      (MaximalContexts.search_cases A N)) with all | bad
  · intro j hj
    exact (test j).mp ((bounded_test_iff M x _ ⟨A,fun _ _ => Iff.rfl⟩ N).mp all j hj)
  obtain ⟨hi,no⟩ := mem_and_iff.mp bad
  refine False.elim (mem_neg_iff.mp no ((test i).mpr (step i hi ?_)))
  intro j hj
  apply (test j).mp
  by_contra h
  have fail := ipra_fact [no := mem_neg_iff.mpr h] => (bit_zero_iff A (Syn.inst j)).iffMpr no
  have ok := ipra_fact [hj] => (search_spec (bit A var) N j var).andE₂.andE₂.impE hj
  simp only [applyBody, bit_subst, Syn.subst_var] at ok
  exact mem_neg_iff.mp ok fail

#print axioms bounded_induction
#print axioms strong_bounded_induction

end LeanProofs.IPRA.Foundations.GeneratedModels.TermHull
