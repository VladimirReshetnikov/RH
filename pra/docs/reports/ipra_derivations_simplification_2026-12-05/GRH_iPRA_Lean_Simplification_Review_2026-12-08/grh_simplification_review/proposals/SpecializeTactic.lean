import ConciseIPRA.Deduction
import Lean.Elab.Tactic

/-!
# Named specialization for object-language derivations

Review candidate at RH 03f1cb4ca1db4a18a1c9b70b7d5c26127a741011.
This is a sibling to the existing goal-closing `ipra_elim`, not a replacement.
It stores the instantiated, normalized derivation under an explicit local name
so callers need not retype a large intermediate formula. It performs no hypothesis search beyond the explicitly supplied object premises.
Normalization uses Lean simp, just as the existing ipra_elim does. The object
derivation steps use existing allE/impE constructors.

Validation: compiled against the pinned repository with Lean 4.32.0.
All four pilot theorems and the omitted-guard checks pass. Printed axioms
are propext and Quot.sound. Production GRH migrations require their own build.
-/

open Lean

syntax "ipra_specialize " term " at " term " as " ident
  (" with " "[" term,* "]")?
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_specialize $h at $t as $name $[with [$ps,*]]? $[using [$ls,*]]?) => do
    let extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
      match ls with | some ls => ls.getElems | none => #[]
    let premises : Array Term :=
      match ps with | some ps => ps.getElems | none => #[]
    let mut result : Term := name
    for p in premises do
      result ← `(term| LeanProofs.ConciseIPRA.Prf.impE $result $p)
    `(tactic|
      (have $name := LeanProofs.ConciseIPRA.Prf.allE $t $h
       simp (config := { failIfUnchanged := false }) [LeanProofs.ConciseIPRA.Syn.inst_zero,
         LeanProofs.ConciseIPRA.Syn.subst_inst_shift, $extra,*] at $name:ident
       replace $name := $result))

namespace LeanProofs.ConciseIPRA.SpecializePilot

open Syn
open scoped Fm

variable {T : ℕ → Type} [Syn T] {Ax : Theory T} {n : ℕ}
  {Γ : List (Fm T n)}

/-- Two successive uses avoid spelling the intermediate quantified formula. -/
theorem specialize_twice (a b : T n)
    (h : Γ ⊢[Ax] Fm.all (Fm.all ((var 1 : T (n + 2)) ≐ var 0))) :
    Γ ⊢[Ax] a ≐ b := by
  ipra_specialize h at a as first
  ipra_specialize first at b as second
  exact second

/-- Explicitly supplied object proof discharges exactly one guard. -/
theorem specialize_guarded (a b : T n)
    (h : Γ ⊢[Ax] Fm.all (((var 0 : T (n + 1)) ≐ Syn.shift a) ⟶
      (var 0 ≐ Syn.shift b))) : Γ ⊢[Ax] a ≐ b := by
  ipra_specialize h at a as result with [Prf.eqRefl a]
  exact result

/-- With no premise supplied, the implication must remain in the local type. -/
theorem preserves_guard (a b : T n)
    (h : Γ ⊢[Ax] Fm.all (((var 0 : T (n + 1)) ≐ Syn.shift a) ⟶
      (var 0 ≐ Syn.shift b))) : Γ ⊢[Ax] a ≐ b := by
  ipra_specialize h at a as result
  fail_if_success exact result
  have guardedResult : Γ ⊢[Ax] (a ≐ a) ⟶ (a ≐ b) := result
  exact guardedResult.impE (Prf.eqRefl a)

/-- Abstract formula guards remain opaque, and a second premise is not inferred. -/
theorem abstract_guards_nonempty (a b : T n) (φ ψ : Fm T n)
    (h : (φ :: ψ :: Γ) ⊢[Ax] Fm.all (φ.shift ⟶ ψ.shift ⟶
      ((var 0 : T (n + 1)) ≐ Syn.shift b))) :
    (φ :: ψ :: Γ) ⊢[Ax] a ≐ b := by
  ipra_specialize h at a as untouched using [Fm.subst_shift]
  fail_if_success exact untouched
  have _guards : (φ :: ψ :: Γ) ⊢[Ax] φ ⟶ ψ ⟶ (a ≐ b) := untouched
  ipra_specialize h at a as afterOne with [Prf.hyp0] using [Fm.subst_shift]
  fail_if_success exact afterOne
  have _oneGuard : (φ :: ψ :: Γ) ⊢[Ax] ψ ⟶ (a ≐ b) := afterOne
  ipra_specialize h at a as result with [Prf.hyp0, Prf.hyp1]
    using [Fm.subst_shift]
  exact result

#print axioms abstract_guards_nonempty
#print axioms specialize_twice
#print axioms specialize_guarded
#print axioms preserves_guard

end LeanProofs.ConciseIPRA.SpecializePilot
