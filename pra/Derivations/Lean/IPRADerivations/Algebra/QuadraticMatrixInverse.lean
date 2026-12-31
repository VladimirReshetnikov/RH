import IPRADerivations.Algebra.QuadraticMatrixBasis

/-! # Exact inverse rows over a quadratic order

A row identity on the basis can be proved before specifying any
modulus. A scaled diagonal map admits the same inverse row at every
local parameter p, with both scales allowed to be signed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exactRow (R F : QBody) (a b e : ZT n) (M N p t y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    QT.eqFm (product R F (liftZ a) (liftZ b) (Syn.shift M) (Syn.shift p) (var 0)
      (Syn.shift y) (Syn.shift z)) (selector (liftZ e) (Syn.shift t) (var 0)))

def uniformRow (R F : QBody) (a b e : ZT n) (M N t y z : PTm n) :=
  Fm.all (exactRow R F (liftZ a) (liftZ b) (liftZ e) (Syn.shift M) (Syn.shift N)
    (var 0) (Syn.shift t) (Syn.shift y) (pairT (var 0) (Syn.shift z)))

theorem exact_basis (R F : QBody) (a b e : ZT n) (K M N p t y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] exactRow R F a b e M N p t y z) :
    Γ ⊢[PRAAx] basisRow R F a b e K M N p t y z :=
  .allImpI (congr_of_eq (Order.shift_one_le hk).wk h.allImpOpen)

/-- The row uses the same selected coordinate for each p. -/
def localSelector : QBody := bundle (k := 3) (selector ⟨var 2,var 3⟩ (var 4) (var 0))

/-- The matrix uses the row index as its selected coordinate and skips p. -/
def localDiagonal : QBody := bundle (k := 3) (selector ⟨var 3,var 4⟩ (var 1) (var 0))

theorem local_selector_at (e : ZT n) (p t j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (localSelector.cell p j (selectorArgs e t)) (selector e t j) := by
  have h := bundle_at (Γ := Γ) (k := 3) (selector ⟨var 2,var 3⟩ (var 4) (var 0))
    j ![p,e.pos,e.neg,t]
  simp only [selector,ZT.subst_mul,ZT.subst_ofNat,PTm.subst_zero,subst_eqb] at h
  exact h

theorem local_diagonal_at (c : ZT n) (p i j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (localDiagonal.cell i j (pairT p (pairT c.pos c.neg)))
      (selector c i j) := by
  have h := bundle_at (Γ := Γ) (k := 3) (selector ⟨var 3,var 4⟩ (var 1) (var 0))
    j ![i,p,c.pos,c.neg]
  simp only [selector,ZT.subst_mul,ZT.subst_ofNat,PTm.subst_zero,subst_eqb] at h
  exact h

private theorem diagonal_product (a b c e d : ZT n) (N p t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N) (h : Γ ⊢[PRAAx] ZT.eq (c*e) d) :
    Γ ⊢[PRAAx] QT.eqFm (product localSelector localDiagonal a b N p j
      (selectorArgs e t) (pairT p (pairT c.pos c.neg))) (selector d t j) := by
  have r := product_selector localSelector localDiagonal a b e N p j t (selectorArgs e t)
    (pairT p (pairT c.pos c.neg)) ht (by
      refine .allImpI ?_
      simp only [selectorArgs,shift_pairT]
      exact local_selector_at (liftZ e) _ _ _)
  have u := local_diagonal_at (Γ := Γ) c p t j
  refine .andI (ZT.eq_trans r.andE₁ ?_) (ZT.eq_trans r.andE₂ ?_)
  · ipra_zlc [scale,selector] ZT.toZ Γ e * u.andE₁ + ZT.toZ Γ (ZT.ofNat (eqb j t)) * h
  · ipra_zlc [scale,selector] ZT.toZ Γ e * u.andE₂

theorem uniform_diagonal (a b c e d : ZT n) (N t : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N) (h : Γ ⊢[PRAAx] ZT.eq (c*e) d) :
    Γ ⊢[PRAAx] uniformRow localSelector localDiagonal a b d N N t
      (selectorArgs e t) (pairT c.pos c.neg) := by
  unfold uniformRow exactRow
  ipra_enter [_hj] with [ht,h] using [selectorArgs,subst_pairT,ZT.subst_eq,ZT.subst_mul]
  exact diagonal_product _ _ (liftZ (liftZ c)) (liftZ (liftZ e)) _ _ _ _ _ ht h

theorem uniform_scaled (a b c e : ZT n) (N t : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] uniformRow localSelector localDiagonal a b (c*e) N N t
      (selectorArgs e t) (pairT c.pos c.neg) :=
  uniform_diagonal a b c e _ N t ht (ZT.eq_refl _)

theorem uniform_identity (a b e : ZT n) (N t : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] uniformRow localSelector localDiagonal a b e N N t
      (selectorArgs e t) (pairT one zero) :=
  uniform_diagonal a b (ZT.ofNat one) e e N t ht (by apply ZT.derive; simp [ZT.toZ_mul,ZT.toZ_ofNat])

#print axioms exact_basis
#print axioms local_selector_at
#print axioms local_diagonal_at
#print axioms uniform_diagonal
#print axioms uniform_scaled
#print axioms uniform_identity

end LeanProofs.IPRA.QBody
