import IPRADerivations.Core.BinderTactics

/-!
# Substitution under induction binders

Shared by goal-directed induction on quantifier-free and bounded formulas.
The tactics supply these lemmas explicitly when pushing substitutions into
shifted parameters and vector literals.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.InductTactics

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

/-- Weaken an integer term by one fresh de Bruijn variable (index `0`). -/
def ztShift {n : ℕ} (u : ZT n) : ZT (n + 1) :=
  u.subst (fun i => Syn.var i.succ)

theorem ztShift_subst_inst {n : ℕ} (u : ZT n) (t : PTm n) :
    (ztShift u).subst (Syn.inst t) = u := by
  rcases u with ⟨p, q⟩
  simp [ztShift, ZT.subst, Syn.subst_subst]

theorem ztShift_subst_repl {n : ℕ} (u : ZT n) (s : PTm (n + 1)) :
    (ztShift u).subst (Syn.repl s) = ztShift u := by
  rcases u with ⟨p, q⟩
  simp [ztShift, ZT.subst, Syn.subst_subst]

theorem fmShift_subst_inst {n : ℕ} (φ : Fm PTm n) (t : PTm n) :
    (Fm.shift φ).subst (Syn.inst t) = φ := by
  rw [Fm.subst_shift]
  simp

theorem fmShift_subst_repl {n : ℕ} (φ : Fm PTm n) (s : PTm (n + 1)) :
    (Fm.shift φ).subst (Syn.repl s) = Fm.shift φ := by
  rw [Fm.subst_shift]
  simp [Fm.shift]

/-- Push substitution into a `Matrix.vecCons` tuple of `PTm` terms. -/
theorem subst_vecCons {n m k : ℕ} (σ : Fin n → PTm m) (x : PTm n) (xs : Fin k → PTm n) :
    (fun i => Syn.subst σ (Matrix.vecCons x xs i)) =
      Matrix.vecCons (Syn.subst σ x) (fun i => Syn.subst σ (xs i)) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- Push substitution into `Matrix.vecEmpty`. -/
theorem subst_vecEmpty {n m : ℕ} (σ : Fin n → PTm m) :
    (fun i : Fin 0 => Syn.subst σ (Matrix.vecEmpty i)) = Matrix.vecEmpty := by
  funext i
  exact Fin.elim0 i

/-- Collapse a constant `Fin 1` function back into a singleton vector literal. -/
theorem vecFun_singleton {α : Type*} (x : α) :
    (fun _ : Fin 1 => x) = ![x] := by
  funext i
  exact Subsingleton.elim i 0 ▸ rfl

end LeanProofs.IPRA.InductTactics
