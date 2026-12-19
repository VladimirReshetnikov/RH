import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelGuard

/-! The Henkin model realizes open formulas at the classes of closed
terms. In particular, the class of the first added constant realizes
the corresponding one-variable theory. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness

variable {S : Set (Fm CTm 0)} {n : ℕ}

private theorem extend (mx : Maximal ConsistentC S) (σ : Fin n → CTm 0) (t : CTm 0) :
    Fin.cases (Quotient.mk (termSetoid mx) t) (fun i => Quotient.mk (termSetoid mx) (σ i)) =
      fun i => Quotient.mk (termSetoid mx) (Syn.subst (Syn.inst t) (Syn.up σ i)) := by
  refine funext (Fin.cases ?_ fun i => ?_) <;> simp

private theorem all_classes {α : Type} {r : Setoid α} (P : Quotient r → Prop) :
    (∀ x, P x) ↔ ∀ t, P (Quotient.mk r t) :=
  ⟨fun h t => h (Quotient.mk r t), fun h x => Quotient.inductionOn x h⟩

private theorem ex_class {α : Type} {r : Setoid α} (P : Quotient r → Prop) :
    (∃ x, P x) ↔ ∃ t, P (Quotient.mk r t) := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x.out, by rwa [Quotient.out_eq]⟩
  · rintro ⟨t, h⟩
    exact ⟨_, h⟩

private theorem eval_closed (mx : Maximal ConsistentC S)
    (hwit : ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S)
    (σ : Fin n → CTm 0) (t : PTm n) :
    (modelOfHenkin mx hwit).val.tm.eval t (fun i => Quotient.mk (termSetoid mx) (σ i)) =
      Quotient.mk (termSetoid mx) (Syn.subst σ (embedTerm t)) := by
  let st := termSetoid mx
  change Quotient.mk st (Syn.subst (fun i => (Quotient.mk st (σ i)).out) (embedTerm t)) = _
  apply Quotient.sound
  exact s_evalSubst_eq mx (embedTerm t) (fun i => Quotient.mk_out (s := st) (σ i))

theorem realized (mx : Maximal ConsistentC S)
    (hwit : ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S)
    (φ : Fm PTm n) (σ : Fin n → CTm 0) :
    (modelOfHenkin mx hwit).val.tm.Holds φ (fun i => Quotient.mk (termSetoid mx) (σ i)) ↔
      (embedFm φ).subst σ ∈ S := by
  induction φ with
  | eq s t =>
    erw [TermModel.Holds, eval_closed mx hwit, eval_closed mx hwit, embedFm, Fm.subst_eq]
    exact Quotient.eq (r := termSetoid mx)
  | bot => exact ⟨False.elim, fun h => max_not_botC mx.1 h⟩
  | and φ ψ a b =>
    erw [TermModel.Holds, a, b, embedFm, Fm.subst_and, max_and_iff mx]
  | or φ ψ a b =>
    erw [TermModel.Holds, a, b, embedFm, Fm.subst_or, max_or_iff mx]
  | imp φ ψ a b =>
    erw [TermModel.Holds, a, b, embedFm, Fm.subst_imp, max_imp_iff mx]
  | all φ ih =>
    erw [TermModel.Holds, all_classes (r := termSetoid mx), embedFm, Fm.subst_all,
      max_all_of_ex mx hwit]
    apply forall_congr'
    intro t
    erw [extend, Fm.subst_subst]
    exact ih _
  | ex φ ih =>
    erw [TermModel.Holds, ex_class (r := termSetoid mx), embedFm, Fm.subst_ex]
    constructor
    · rintro ⟨t, h⟩
      erw [extend] at h
      have a := (ih _).mp h
      rw [← Fm.subst_subst] at a
      exact max_closeC mx (Γ := [_]) (by simp [UsesC, a]) (.exI t Prf.hyp0)
    · intro h
      obtain ⟨t, a⟩ := hwit _ h
      refine ⟨t, ?_⟩
      erw [extend]
      rw [Fm.subst_subst] at a
      exact (ih _).mpr a

theorem pointed (S : Set (Fm CTm 0)) (mx : Maximal ConsistentC S)
    (hwit : ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S) :
    ∃ (M : PRAModel) (x : M.V), ∀ φ : Fm PTm 1,
      M.tm.Holds φ ![x] ↔ (embedFm φ).subst (fun _ => CTm.const 0) ∈ S := by
  let x := Quotient.mk (termSetoid mx) (CTm.const 0)
  refine ⟨(modelOfHenkin mx hwit).val, x, fun φ => ?_⟩
  erw [show ![x] = (fun _ : Fin 1 => x) by funext i; fin_cases i; rfl]
  exact realized mx hwit φ (fun _ => CTm.const 0)

#print axioms realized
#print axioms pointed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHenkin
