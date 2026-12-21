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

/-- Read the substitution by successive variables as weakening. -/
theorem subst_var_succ {n : ℕ} (t : PTm n) :
    Syn.subst (fun i => (Syn.var i.succ : PTm (n + 1))) t = Syn.shift t := rfl

/-- Substitution fixes the two small dimensions that recur in bounded formulas. -/
theorem subst_one {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (one : PTm n) = one :=
  congrArg ConciseIPRA.PTm.succ (ConciseIPRA.PTm.subst_zero σ)

theorem subst_two {n m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (two : PTm n) = two :=
  congrArg ConciseIPRA.PTm.succ (subst_one σ)

/-- Lifting twice fixes the outer of the two bound variables. -/
theorem up_up_one {n m : ℕ} (σ : Fin n → PTm m) : Syn.up (Syn.up σ) 1 = var 1 := by
  rw [Syn.up_one, Syn.up_zero, Syn.shift_var, Fin.succ_zero_eq_one]

/-- Substitution under a binder after `Syn.shift` has been unfolded on both sides. -/
theorem subst_up_shift_raw {n m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => Syn.var i.succ) t) =
      Syn.subst (fun i => Syn.var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

/-- Recognize an unfolded weakening and leave the result in `Syn.shift` form. -/
theorem subst_up_shift_fold {n m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => Syn.var i.succ) t) =
      Syn.shift (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

/-- Cancel instantiation against a weakening that a binder tactic has unfolded. -/
theorem subst_inst_shift_raw {n : ℕ} (u t : PTm n) :
    Syn.subst (Syn.inst u) (Syn.subst (fun i => Syn.var i.succ) t) = t :=
  Syn.subst_inst_shift u t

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
