import IPRADerivations.Algebra.QuadraticFrameCancellation
import IPRADerivations.Algebra.QuadraticProductScale

/-! # Composing scaled inverse rows over a quadratic order

If R A gives a scaled coordinate row and M N gives a scaled
identity, the corresponding row of (R M) (N A) carries both
factors. Neither factor has to be invertible modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ subst_args)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_row_at (R A : QBody) (a b e : ZT n) (K M N p t y z j : PTm n)
    (h : Γ ⊢[PRAAx] basisRow R A a b e K M N p t y z) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] congr (product R A a b M p j y z) (selector e t j) K := by
  ipra_elim h at j with [hj] using [basisRow,congr,product,sum,termArgs,selector,subst_remainder,
    ZB.subst_sum,subst_args,subst_pairT,ZT.subst_mul,ZT.subst_ofNat,subst_eqb,liftZ,ZT.subst_inst_shift]

private def scaledMatrix (A : QBody) :=
  bundle (k := 3) (scale ⟨var 2,var 3⟩ (A.cell (var 1) (var 0) (var 4)))

private theorem scaled_at (A : QBody) (e : ZT n) (i j z : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((scaledMatrix A).cell i j (selectorArgs e z)) (scale e (A.cell i j z)) := by
  have t := bundle_at (Γ := Γ) (k := 3) (scale ⟨var 2,var 3⟩ (A.cell (var 1) (var 0) (var 4)))
    j ![i,e.pos,e.neg,z]
  simp only [scale,cell,val,ZT.subst_mul,ZB.subst_val,subst_pairT] at t
  exact t

theorem product_mod_scale_right (A B D : QBody) (a b e : ZT n) (K N i j x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      congr (B.cell (var 0) (Syn.shift j) (Syn.shift y))
        (scale (liftZ e) (D.cell (var 0) (Syn.shift j) (Syn.shift z))) (Syn.shift K))) :
    Γ ⊢[PRAAx] congr (product A B a b N i j x y) (scale e (product A D a b N i j x z)) K := by
  have s := product_scale_right (Γ := Γ) A (scaledMatrix D) D a b e N i j x (selectorArgs e z) z (by
    refine .allImpI ?_
    simp only [selectorArgs,shift_pairT]
    exact scaled_at D (liftZ e) _ _ _)
  refine congr_trans (product_mod_right _ _ _ _ _ _ _ _ _ _ _ _ _ hk (.allImpI ?_)) (congr_of_eq hk s)
  simp only [selectorArgs,shift_pairT]
  exact congr_trans h.allImpOpen
    (congr_symm (congr_of_eq (Order.shift_one_le hk).wk (scaled_at D (liftZ e) _ _ _)))

theorem compose_inverse_entry (R M N A : QBody) (a b e f : ZT n) (K L i j r x y z : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] lt j L)
    (h : Γ ⊢[PRAAx] basisRow R A a b e K L L i i r z)
    (g : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      basisRow M N (liftZ a) (liftZ b) (liftZ f) (Syn.shift K) (Syn.shift L) (Syn.shift L)
        (var 0) (var 0) (Syn.shift x) (Syn.shift y))) :
    Γ ⊢[PRAAx] congr (product (R.mul M) (N.mul A) a b L i j
      (mulArgs a b L r x) (mulArgs a b L y z)) (selector (e*f) i j) K := by
  have s := product_assoc (Γ := Γ) R M (N.mul A) a b L L i j r x (mulArgs a b L y z)
  have t := basis_row_at R A a b e K L L i i r z j h hj
  refine congr_trans (congr_symm (congr_of_eq hk s))
    (congr_trans (product_mod_scale_right _ _ _ _ _ f _ _ _ _ _ _ _ hk ?_)
      (congr_trans (congr_scale f hk t) (congr_of_eq hk ?_)))
  · ipra_enter [hd] with [hk] using [mulArgs,subst_args,subst_pairT]
    ipra_scope d sh Δ
    have u := mul_at (Γ := Δ) M (N.mul A) (liftZ a) (liftZ b) (sh L) d (sh j) (sh x)
      (mulArgs (liftZ a) (liftZ b) (sh L) (sh y) (sh z))
    exact congr_trans (congr_of_eq hk u)
      (basis_product M N A _ _ _ _ _ _ _ _ _ _ _ _ hk hd g.allImpOpen)
  · refine .andI ?_ ?_ <;> ipra_lc [scale,selector]

#print axioms basis_row_at
#print axioms product_mod_scale_right
#print axioms compose_inverse_entry

end LeanProofs.IPRA.QBody
