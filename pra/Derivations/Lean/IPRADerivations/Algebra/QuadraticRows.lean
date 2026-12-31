import IPRADerivations.Algebra.QuadraticPrincipalImage

/-! # Quadratic columns with a variable number of entries

Each coordinate is a signed row program. A matrix uses the row
index as the first field of the parameter. Both dimensions can
be terms of the object theory. -/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra

variable {n k : ℕ} {Γ : List (Fm PTm n)}

structure QBody where
  re : ZB
  im : ZB

namespace QBody

def val (f : QBody) (i x : PTm n) : QT n := ⟨f.re.val i x, f.im.val i x⟩

def cell (f : QBody) (i j x : PTm n) := f.val j (pairT i x)

def sum (f : QBody) (N x : PTm n) : QT n := ⟨f.re.sum N x, f.im.sum N x⟩

def bundle (v : QT (k+2)) : QBody := ⟨ZB.bundle v.re, ZB.bundle v.im⟩

theorem bundle_at (v : QT (k+2)) (i : PTm n) (xs : Fin (k+1) → PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((bundle v).val i (pairVector k xs))
      ⟨v.re.subst (Matrix.vecCons i xs), v.im.subst (Matrix.vecCons i xs)⟩ :=
  .andI (ZB.bundle_at _ _ _) (ZB.bundle_at _ _ _)

def transpose (f : QBody) := bundle (k := 1) (f.cell (var 0) (var 1) (var 2))

theorem transpose_at (f : QBody) (i j x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (f.transpose.cell j i x) (f.cell i j x) := by
  have e := bundle_at (Γ := Γ) (k := 1) (f.cell (var 0) (var 1) (var 2)) i ![j,x]
  simp only [cell,val,ZB.subst_val,subst_pairT] at e
  exact e

#print axioms bundle_at
#print axioms transpose_at

end QBody

end LeanProofs.IPRA
