import IPRADerivations.Algebra.QuadraticMatrixProduct
import IPRADerivations.Core.RewriteTactics

/-! # Linear combinations of quadratic matrices

Fix an entry (i,l) and arrange the values of a family there in
a row indexed by t. The product with a column of W gives the
entry of the weighted sum of the matrices. The same column can
also be read in consecutive blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def family (X : QBody) := bundle (k := 3)
  (X.cell (var 1) (var 2) (pairT (var 3) (pairT (var 0) (var 4))))

theorem family_at (X : QBody) (i l p x t : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((family X).cell i t (pairT l (pairT p x)))
      (X.cell i l (pairT p (pairT t x))) := by
  have e := bundle_at (Γ := Γ) (k := 3)
    (X.cell (var 1) (var 2) (pairT (var 3) (pairT (var 0) (var 4)))) t ![i,l,p,x]
  simp only [cell,val,ZB.subst_val,subst_pairT] at e
  exact e

def linear (X W : QBody) (a b : ZT n) (N i l j p x y : PTm n) :=
  product (family X) W a b N i j (pairT l (pairT p x)) y

def slices (W : QBody) := bundle (k := 3)
  (W.cell (var 1*var 2+var 0) (var 3) (var 4))

def sliceArgs (R j y : PTm n) := pairT R (pairT j y)

theorem slices_at (W : QBody) (R j y u k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((slices W).cell u k (sliceArgs R j y))
      (W.cell (u*R+k) j y) := by
  have e := bundle_at (Γ := Γ) (k := 3)
    (W.cell (var 1*var 2+var 0) (var 3) (var 4)) k ![u,R,j,y]
  simp only [cell,val,ZB.subst_val,subst_pairT,PTm.subst_mul,PTm.subst_add] at e
  exact e

theorem linear_congr (X W : QBody) (a b : ZT n) (N j p x y : PTm n) {i l h k : PTm n}
    (hi : Γ ⊢[PRAAx] i ≐ h) (hl : Γ ⊢[PRAAx] l ≐ k) :
    Γ ⊢[PRAAx] QT.eqFm (linear X W a b N i l j p x y) (linear X W a b N h k j p x y) := by
  unfold linear product sum termArgs
  refine .andI ?_ ?_ <;>
    ipra_rw [hi,hl] using [ZT.subst_eq,ZB.subst_sum,Algebra.QuadraticPrincipalIdeal.subst_args,subst_pairT] <;>
    exact ZT.eq_refl _

#print axioms linear_congr
#print axioms family_at
#print axioms slices_at

end LeanProofs.IPRA.QBody
