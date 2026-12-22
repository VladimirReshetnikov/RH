import IPRADerivations.Core.Basic

/-!
# Induction with the substitutions pushed through

Quantifier-free induction on variable `0` comes in two forms.

* `ind φ hφ h0 hS` derives `φ` over `k + 1` variables in the empty context from the base case `φ[0]` and the step
  `φ ⊢ φ[succ (var 0)]`.
* `PRA.qfInd φ hφ h0 hS` derives `∀ φ` in a context `Γ` from the base case `Γ ⊢ φ[0]` and the step
  `φ, Γ↑ ⊢ φ[succ (var 0)]`.

Both goals come with the substitution written as `φ.subst (Syn.inst zero)` and `φ.subst (repl (succ (var 0)))`,
and every use pushed it through the formula by a `simp only` list of its own. The tactics do both steps:

    ipra_ind                       -- `ind`, `φ.QF` by `trivial`
    ipra_ind (⟨le_QF _ _, trivial⟩) [subst_le, subst_ap2]
    ipra_qfind (le_QF _ _) [subst_law]      -- `PRA.qfInd`

leave the base case and the step, in this order, with the substitutions pushed through equations, connectives,
`+`, `*`, `monus`, `pred`, numerals and variables (for `ipra_qfind` also through the shifted parameters); the
bracket adds the substitution lemmas of the other symbols that occur.

When the goal is already an instance `P[N]`, use `ipra_qfind_at N with P`.
This discharges the instantiation equality and simplifies both induction
goals with the registered substitution lemmas. As with `ipra_qfind`, a QF
proof and extra simplification rules are optional. When ordinary `simp`
unfolds the predicate too far, `only [rules]` applies the listed rules
first, followed by the standard substitutions from `ipra_qfind`.
-/

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open ConciseIPRA.PTm (succ zero)
open scoped Fm

/-- A shifted parameter is unchanged by the step substitution. -/
@[simp] theorem subst_repl_shift {n : ℕ} (s : PTm (n + 1)) (t : PTm n) :
    Syn.subst (repl s) (Syn.shift t) = Syn.shift t := by
  rw [Syn.subst_shift]; simp only [Syn.repl_succ]; rfl

/-- Unbounded quantifier-free induction instantiated at `N` and matched to the goal up to a substitution equality. -/
theorem qfInd_of_eq {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) (P : Fm PTm (n + 1)) (hP : P.QF)
    {target : Fm PTm n} (heq : P.subst (Syn.inst N) = target)
    (base : Γ ⊢[PRAAx] P.subst (Syn.inst zero))
    (step : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (Syn.repl (succ (Syn.var 0)))) :
    Γ ⊢[PRAAx] target :=
  heq ▸ Prf.allE N (PRA.qfInd P hP base step)

end LeanProofs.IPRA

/-- The substitution lemmas shared by `ipra_ind` and `ipra_qfind`. -/
syntax "ipra_ind_simp" Lean.Parser.Tactic.optConfig (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

open Lean.Parser.Tactic in
macro_rules
  | `(tactic| ipra_ind_simp $cfg:optConfig $[[$ls,*]]?) => do
    let extra := (ls.map (·.getElems)).getD #[]
    `(tactic| simp $cfg:optConfig only [$extra,*, LeanProofs.ConciseIPRA.Fm.subst_eq, LeanProofs.ConciseIPRA.Fm.subst_imp,
        LeanProofs.ConciseIPRA.Fm.subst_and, LeanProofs.ConciseIPRA.Fm.subst_or,
        LeanProofs.IPRA.PTm.subst_add, LeanProofs.IPRA.PTm.subst_mul, LeanProofs.IPRA.PTm.subst_monus,
        LeanProofs.IPRA.PTm.subst_pred, LeanProofs.IPRA.PTm.subst_num,
        LeanProofs.ConciseIPRA.PTm.subst_zero, LeanProofs.ConciseIPRA.PTm.subst_succ,
        LeanProofs.ConciseIPRA.Syn.subst_var, LeanProofs.ConciseIPRA.Syn.inst_zero,
        LeanProofs.ConciseIPRA.Syn.inst_one, LeanProofs.IPRA.inst_two, LeanProofs.IPRA.inst_three,
        LeanProofs.IPRA.inst_four, LeanProofs.ConciseIPRA.Syn.repl_zero, LeanProofs.IPRA.repl_one,
        LeanProofs.IPRA.repl_two, LeanProofs.IPRA.repl_three, LeanProofs.IPRA.repl_four])

/-- `ipra_ind (hQF) [l₁, …]`: quantifier-free induction on variable `0` in the empty context, leaving the base
case and the step with the substitutions pushed through the formula. -/
syntax "ipra_ind" (" (" term ")")? (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_ind) => `(tactic| ipra_ind (trivial))
  | `(tactic| ipra_ind [$ls,*]) => `(tactic| ipra_ind (trivial) [$ls,*])
  | `(tactic| ipra_ind ($qf)) => `(tactic| (refine LeanProofs.IPRA.ind _ $qf ?_ ?_ <;> ipra_ind_simp))
  | `(tactic| ipra_ind ($qf) [$ls,*]) =>
    `(tactic| (refine LeanProofs.IPRA.ind _ $qf ?_ ?_ <;> ipra_ind_simp [$ls,*]))

/-- `ipra_qfind (hQF) [l₁, …]`: quantifier-free induction on variable `0` in a context (`PRA.qfInd`), leaving
the base case and the step with the substitutions pushed through the formula and the shifted parameters. -/
syntax "ipra_qfind" (" (" term ")")? (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_qfind) => `(tactic| ipra_qfind (trivial))
  | `(tactic| ipra_qfind [$ls,*]) => `(tactic| ipra_qfind (trivial) [$ls,*])
  | `(tactic| ipra_qfind ($qf)) =>
    `(tactic| (refine LeanProofs.ConciseIPRA.PRA.qfInd _ $qf ?_ ?_ <;>
        ipra_ind_simp [LeanProofs.ConciseIPRA.Syn.subst_inst_shift, LeanProofs.IPRA.subst_repl_shift]))
  | `(tactic| ipra_qfind ($qf) [$ls,*]) =>
    `(tactic| (refine LeanProofs.ConciseIPRA.PRA.qfInd _ $qf ?_ ?_ <;>
        ipra_ind_simp [$ls,*, LeanProofs.ConciseIPRA.Syn.subst_inst_shift, LeanProofs.IPRA.subst_repl_shift]))

namespace LeanProofs.IPRA.InductionTactic

open Lean

/-- Both induction rules instantiate the predicate at the target index and
reduce the same substitutions in the base and successor cases. -/
def applyAt (rule N P : Term) (qf : Option Term) (strict : Bool)
    (extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) : MacroM Lean.Syntax.Tactic := do
  let h : Term ← match qf with
    | some proof => pure proof
    | none => `(term| by trivial)
  if strict then
    -- Rewrite abbreviations before simplifying their underlying arithmetic.
    return ← `(tactic| (refine $rule $N $P ($h) ?_ ?_ ?_ <;>
      (simp -failIfUnchanged only [$extra,*]) <;>
      ipra_ind_simp [ConciseIPRA.Syn.subst_inst_shift, subst_repl_shift]))
  `(tactic| (refine $rule $N $P ($h) (by
      simp [ConciseIPRA.Syn.inst_zero, ConciseIPRA.Syn.subst_inst_shift, $extra,*]) ?_ ?_ <;>
    simp [ConciseIPRA.Syn.inst_zero, ConciseIPRA.Syn.subst_inst_shift,
      ConciseIPRA.Syn.repl_zero, subst_repl_shift, $extra,*]))

end LeanProofs.IPRA.InductionTactic

/-- `ipra_qfind_at N with P (hQF)? [l₁, …]?`: unbounded quantifier-free induction instantiated at `N`. -/
syntax "ipra_qfind_at " term " with " term:max (" (" term ")")?
  (&" only")? (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_qfind_at $N with $P $[($qf)]? $[only%$strict]? $[[$ls,*]]?) => do
    LeanProofs.IPRA.InductionTactic.applyAt (← `(term| LeanProofs.IPRA.qfInd_of_eq))
      N P qf strict.isSome ((ls.map (·.getElems)).getD #[])

/-- Simplify the standard substitutions after instantiating a quantified proof.
List the substitution rules specific to the predicate being instantiated. -/
syntax "ipra_simpa_inst" " [" Lean.Parser.Tactic.simpLemma,* "]" " using " term : tactic

macro_rules
  | `(tactic| ipra_simpa_inst [$rules,*] using $proof) =>
    `(tactic| simpa only [$rules,*, LeanProofs.ConciseIPRA.Syn.subst_var,
      LeanProofs.ConciseIPRA.Syn.inst_zero, LeanProofs.ConciseIPRA.Syn.subst_inst_shift] using $proof)
