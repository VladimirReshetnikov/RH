import IPRADerivations.Analysis.LinearAlgebra.Matrices.MatrixProductTactic
import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations

/-!
# Gaussian matrices modulo provable equality after normalization

Left multiplication by the identity recodes each entry of the indicated
rectangle. Products are already canonical. Thus both unit laws hold in
the quotient even when the initial table has noncanonical entries.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixQuotient

open_ipra
open GaussianRationalRightMapRank (rightMap)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadMatrixTrace (same chain flip pre)
open SpreadCodedMatrixAlgebra (same_refl matId matId_canonical canonicalCells rightMap_canonical
  rightMap_id_left rightMap_id_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N K P : PTm n}

def normalized (A M N : PTm n) := rightMap (matId M) A M M N

def matrixSetoid (Γ : List (Fm PTm n)) (M N : PTm n) : Setoid (PTm n) where
  r A B := Γ ⊢[PRAAx] same (normalized A M N) (normalized B M N) M N
  iseqv := {
    refl := fun A => same_refl (normalized A M N) M N
    symm := fun h => flip h
    trans := fun h k => chain h k }

def Rect (Γ : List (Fm PTm n)) (M N : PTm n) : Type := Quotient (matrixSetoid Γ M N)

def view (Γ : List (Fm PTm n)) (M N A : PTm n) : Rect Γ M N :=
  Quotient.mk (matrixSetoid Γ M N) A

theorem view_eq_iff {A B : PTm n} :
    view Γ M N A = view Γ M N B ↔
      (Γ ⊢[PRAAx] same (normalized A M N) (normalized B M N) M N) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem sound {A B : PTm n} (h : Γ ⊢[PRAAx] same A B M N) :
    view Γ M N A = view Γ M N B :=
  view_eq_iff.mpr (pre (matId M) M h)

/-- Recover the original entry codes when the endpoints are canonical. -/
theorem derive {A B : PTm n} (ha : Γ ⊢[PRAAx] canonicalCells A M N)
    (hb : Γ ⊢[PRAAx] canonicalCells B M N) (h : view Γ M N A = view Γ M N B) :
    Γ ⊢[PRAAx] same A B M N :=
  ipra_chain chain [flip (rightMap_id_left A M N ha), view_eq_iff.mp h, rightMap_id_left B M N hb]

@[elab_as_elim] theorem ind {motive : Rect Γ M N → Prop}
    (h : ∀ A, motive (view Γ M N A)) (X : Rect Γ M N) : motive X := Quotient.ind h X

/-- In (I A)(I B), the first factor is canonical and absorbs the inner identity. -/
private theorem normalized_mul (A B M K N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (normalized A M K) (normalized B K N) M K N)
      (normalized (rightMap A B M K N) M N) M N :=
  ipra_chain chain [flip (SpreadMatrixTrace.assoc (normalized A M K) (matId K) B M K K N),
    SpreadMatrixTrace.post B N (rightMap_id_right _ _ _ (rightMap_canonical (matId M) A M M K)),
    SpreadMatrixTrace.assoc (matId M) A B M M K N]

def mul : Rect Γ M K → Rect Γ K N → Rect Γ M N :=
  Quotient.map₂ (fun A B => rightMap A B M K N) fun A A' h B B' k =>
    ipra_chain chain [flip (normalized_mul A B M K N), SpreadMatrixTrace.post (normalized B K N) N h,
      pre (normalized A' M K) M k, normalized_mul A' B' M K N]

def unit (Γ : List (Fm PTm n)) (M : PTm n) : Rect Γ M M := view Γ M M (matId M)

local infixl:70 " ◆ " => mul

theorem view_mul (A B M K N : PTm n) :
    view Γ M N (rightMap A B M K N) = view Γ M K A ◆ view Γ K N B := rfl

theorem view_unit (M : PTm n) : view Γ M M (matId M) = unit Γ M := rfl

theorem assoc (x : Rect Γ M N) (y : Rect Γ N K) (z : Rect Γ K P) :
    (x ◆ y) ◆ z = x ◆ (y ◆ z) := by
  induction x using ind
  induction y using ind
  induction z using ind
  exact sound (SpreadMatrixTrace.assoc _ _ _ _ _ _ _)

theorem unit_mul (x : Rect Γ M N) : unit Γ M ◆ x = x := by
  induction x using ind
  rw [← view_unit, ← view_mul, view_eq_iff]
  exact rightMap_id_left _ _ _ (rightMap_canonical _ _ _ _ _)

theorem mul_unit (x : Rect Γ M N) : x ◆ unit Γ N = x := by
  induction x using ind
  rename_i A
  rw [← view_unit, ← view_mul, view_eq_iff]
  exact chain (flip (SpreadMatrixTrace.assoc (matId M) A (matId N) M M N N))
    (rightMap_id_right _ _ _ (rightMap_canonical _ _ _ _ _))

/-- As for rational matrices, keep an arbitrary trailing factor for rewriting. -/
theorem post {A B : PTm n} (h : Γ ⊢[PRAAx] same A B M N) (K : PTm n) (X : Rect Γ N K) :
    view Γ M N A ◆ X = view Γ M N B ◆ X :=
  congrArg (fun Y => Y ◆ X) (sound h)

theorem derive_of_post {A B : PTm n} (ha : Γ ⊢[PRAAx] canonicalCells A M N)
    (hb : Γ ⊢[PRAAx] canonicalCells B M N)
    (h : ∀ X : Rect Γ N N, view Γ M N A ◆ X = view Γ M N B ◆ X) :
    Γ ⊢[PRAAx] same A B M N :=
  derive ha hb (by simpa only [mul_unit] using h (unit Γ N))

/-- Gaussian products are generated tables. Agreement of the entries
determines the entire code, even when the inner dimensions differ. -/
theorem product_code {A B C D : PTm n}
    (h : Γ ⊢[PRAAx] same (rightMap A B M N K) (rightMap C D M P K) M K) :
    Γ ⊢[PRAAx] rightMap A B M N K ≐ rightMap C D M P K :=
  (GaussianRightMapCode.coordinate_right_map A B M N K).eqSymm.eqTrans
    (((SpreadMatrixTrace.same_iff_coordinates _ _ _ _).iffMpr h).eqTrans
      (GaussianRightMapCode.coordinate_right_map C D M P K))

open Lean Elab Tactic

/-- Use `same` derivations to rewrite products of Gaussian matrices.
The goal compares actual entry codes. Each side must be a product, an
identity, or a matrix with a local proof of `canonicalCells`. When both
sides are products, the goal may also compare the entire codes. -/
syntax "ipra_gauss_mat_mul" (" [" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_gauss_mat_mul $[[$hs,*]]?) => do
    -- Match the outer constructor without unfolding a coded table.
    let canonical ← `(tactic| with_reducible first
      | assumption
      | apply rightMap_canonical
      | apply matId_canonical)
    let reduce ← `(tactic| refine derive_of_post (by $canonical:tactic) (by $canonical:tactic) ?_)
    MatrixProductTactic.prove (← `(post)) reduce
      #[← `(view_mul), ← `(view_unit), ← `(assoc), ← `(unit_mul)] (hs.map (·.getElems) |>.getD #[])
      (productCode := some (← `(product_code)))

#print axioms derive_of_post
#print axioms derive
#print axioms assoc
#print axioms unit_mul
#print axioms mul_unit

end LeanProofs.IPRA.Analysis.GaussianMatrixQuotient
