import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Combining bounded conditions on a common index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.TermHull

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

theorem BoundedTest.and {k : ℕ} {φ ψ : Fm PTm k} (p : BoundedTest φ) (q : BoundedTest ψ) :
    BoundedTest (φ ⋏ ψ) := by
  obtain ⟨A,hA⟩ := p
  obtain ⟨B,hB⟩ := q
  exact ⟨.and A B, fun M e => and_congr (hA M e) (hB M e)⟩

theorem BoundedTest.imp {k : ℕ} {φ ψ : Fm PTm k} (p : BoundedTest φ) (q : BoundedTest ψ) :
    BoundedTest (φ ⟶ ψ) := by
  obtain ⟨A,hA⟩ := p
  obtain ⟨B,hB⟩ := q
  exact ⟨.imp A B, fun M e => imp_congr (hA M e) (hB M e)⟩

theorem BoundedTest.ex {k : ℕ} {φ : Fm PTm (k+1)} (B : PTm k) (h : BoundedTest φ) :
    BoundedTest (.ex (lt (var 0) (Syn.shift B) ⋏ φ)) := by
  obtain ⟨A,eq⟩ := h
  refine ⟨.ex B A, fun M e => ?_⟩
  exact exists_congr fun _ => and_congr Iff.rfl (eq M _)

/-- Both tests may contain further bounded quantifiers depending on the index. -/
theorem bounded_and_iff (M : PRAModel) (x : M.V) (φ ψ : Fm PTm 2)
    (p : BoundedTest φ) (q : BoundedTest ψ) (N : PTm 1) :
    Fm.all (lt (var 0) (Syn.shift N) ⟶ φ ⋏ ψ) ∈ theory M x ↔
      ∀ i : PTm 1, lt i N ∈ theory M x →
        φ.subst (Syn.inst i) ∈ theory M x ∧ ψ.subst (Syn.inst i) ∈ theory M x :=
  bounded_test_iff M x _ (p.and q) N

#print axioms BoundedTest.and
#print axioms BoundedTest.imp
#print axioms BoundedTest.ex
#print axioms bounded_and_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.TermHull
