import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-!
# Rectangular matrices modulo provable equality of their entries

Rows and columns are iPRA terms. A matrix in this quotient is represented
by one coded table. Equality in the quotient gives an iPRA derivation of
`matEq` by `derive`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixQuotient

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N K P : PTm n}

def matrixSetoid (Γ : List (Fm PTm n)) (M N : PTm n) : Setoid (PTm n) where
  r A B := Γ ⊢[PRAAx] matEq A B M N
  iseqv := ⟨fun A => matEq_refl A M N, matEq_symm, matEq_trans⟩

def Rect (Γ : List (Fm PTm n)) (M N : PTm n) : Type :=
  Quotient (matrixSetoid Γ M N)

def view (Γ : List (Fm PTm n)) (M N A : PTm n) : Rect Γ M N :=
  Quotient.mk (matrixSetoid Γ M N) A

theorem sound {A B : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N) :
    view Γ M N A = view Γ M N B := Quotient.sound h

theorem derive {A B : PTm n} (h : view Γ M N A = view Γ M N B) :
    Γ ⊢[PRAAx] matEq A B M N := Quotient.exact h

@[elab_as_elim] theorem ind {motive : Rect Γ M N → Prop}
    (h : ∀ A, motive (view Γ M N A)) (X : Rect Γ M N) : motive X := Quotient.ind h X

def mul : Rect Γ M K → Rect Γ K N → Rect Γ M N :=
  Quotient.map₂ (fun A B => matMul A B M K N) fun _ _ h _ _ h' => matEq_matMul h h'

def unit (Γ : List (Fm PTm n)) (M : PTm n) : Rect Γ M M := view Γ M M (identityMat M)

local infixl:70 " ◆ " => mul

theorem view_mul (A B M K N : PTm n) :
    view Γ M N (matMul A B M K N) = view Γ M K A ◆ view Γ K N B := rfl

theorem view_unit (M : PTm n) : view Γ M M (identityMat M) = unit Γ M := rfl

theorem assoc (x : Rect Γ M N) (y : Rect Γ N K) (z : Rect Γ K P) :
    (x ◆ y) ◆ z = x ◆ (y ◆ z) := by
  induction x using ind
  induction y using ind
  induction z using ind
  exact sound (matMul_assoc _ _ _ _ _ _ _)

theorem unit_mul (x : Rect Γ M N) : unit Γ M ◆ x = x := by
  induction x using ind
  exact sound (matMul_id_left _ _ _)

theorem mul_unit (x : Rect Γ M N) : x ◆ unit Γ N = x := by
  induction x using ind
  exact sound (matMul_id_right _ _ _)

/-- Multiplication on the right by an arbitrary matrix leaves the rest of a
product available for rewriting. For example, after applying `assoc` the
equation `A B = D` becomes `A (B X) = D X` for every compatible `X`. -/
theorem post {A B : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N) (K : PTm n) (X : Rect Γ N K) :
    view Γ M N A ◆ X = view Γ M N B ◆ X :=
  congrArg (fun Y => Y ◆ X) (sound h)

/-- Recover an iPRA derivation by taking the identity as the right factor. -/
theorem derive_of_post {A B : PTm n}
    (h : ∀ X : Rect Γ N N, view Γ M N A ◆ X = view Γ M N B ◆ X) :
    Γ ⊢[PRAAx] matEq A B M N :=
  derive (by simpa only [mul_unit] using h (unit Γ N))

open Lean Elab Tactic

/-- Prove a rectangular `matEq` by associativity, identity laws and the
given `matEq` derivations, used left to right. For example,
`ipra_mat_mul [hAB, hCD]` rewrites either pair inside longer products.
Use `matEq_symm h` to reverse a hypothesis. -/
syntax "ipra_mat_mul" (" [" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_mat_mul $[[$hs,*]]?) => focus do
    let mut ids : Array Ident := #[]
    for h in hs.map (·.getElems) |>.getD #[] do
      let i := mkIdent (← mkFreshUserName `matrix_rule)
      evalTactic (← `(tactic| have $i := post $h))
      ids := ids.push i
    evalTactic (← `(tactic| apply derive_of_post))
    evalTactic (← `(tactic| intro))
    evalTactic (← `(tactic| simp -failIfUnchanged only [view_mul, view_unit, assoc, unit_mul]
      at $ids* ⊢))
    unless (← getGoals).isEmpty do
      let rules ← ids.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:ident)
      evalTactic (← `(tactic| simp only [$rules,*]))
      evalTactic (← `(tactic| done))

end LeanProofs.IPRA.Analysis.RationalMatrixQuotient
