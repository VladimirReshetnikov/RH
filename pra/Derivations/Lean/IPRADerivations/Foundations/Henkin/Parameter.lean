import IPRADerivations.Foundations.ModelCompleteness

/-! A distinguished constant names the input. A common realization
rules out a refutation of the named hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.Henkin

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx)

def named (a : Fm PTm 1) := (embedFm a).subst (fun _ => CTm.const 0 : Fin 1 → CTm 0)

theorem named_bound (a : Fm PTm 1) : maxConstFm (named a) ≤ 1 :=
  maxConstFm_subst (σ := fun _ : Fin 1 => (CTm.const 0 : CTm 0))
    (fun _ => le_rfl) _ (by rw [maxConstFm_embedFm]; decide)

def restore (a : Fm CTm 0) := eraseCFm (replaceConstFm 0 a)

theorem restore_named (a : Fm PTm 1) : restore (named a) = a := by
  have e : (fun _ : Fin 1 => (CTm.const 0 : CTm 0)) = Syn.inst (CTm.const 0) := by
    funext i
    fin_cases i
    rfl
  unfold restore named
  rw [e, replaceConstFm_inst_of_le (by rw [maxConstFm_embedFm]), eraseCFm_embedFm]

theorem no_refutation {Δ : List (Fm CTm 0)} (M : PRAModel) (x : M.V)
    (h : ∀ a ∈ Δ, M.tm.Holds (restore a) ![x]) : ¬ (Δ ⊢[CPRAExt] Fm.bot) := by
  intro proof
  have refute := eraseC_prf (replaceConst_prf 0 proof)
  rw [List.map_map] at refute
  have valid : ∀ {k : ℕ} {a : Fm PTm k}, CPRAAx k a → ∀ e : Fin k → M.V, M.tm.Holds a e := by
    rintro k a (ha | ⟨b, rfl⟩) e
    · exact M.valid ha e
    · exact Classical.em (M.tm.Holds b e)
  refine M.tm.sound valid refute ![x] ?_
  intro a mem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
  exact h b hb

#print axioms named_bound
#print axioms restore_named
#print axioms no_refutation

/-! ## The point named by the first constant -/

variable {S : Set (Fm CTm 0)} {n : ℕ}

theorem realized (mx : Maximal ConsistentC S)
    (hwit : ∀ ψ : Fm CTm 1, Fm.ex ψ ∈ S → ∃ t : CTm 0, ψ.subst (Syn.inst t) ∈ S)
    (φ : Fm PTm n) (σ : Fin n → CTm 0) :
    (modelOfHenkin mx hwit).val.tm.Holds φ (fun i => Quotient.mk (termSetoid mx) (σ i)) ↔
      (embedFm φ).subst σ ∈ S :=
  modelOfHenkin_realized mx hwit φ σ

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

end LeanProofs.IPRA.Foundations.Henkin
