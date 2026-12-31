import IPRADerivations.Algebra.QuadraticPullbackMod

/-! # A scaled Gram identity from an adjoint and a left inverse

If U* G ≡ H V and V U ≡ e I modulo K, then U* G U ≡ e H.
The argument works over the whole quadratic order modulo K, including
when e vanishes or is a zero divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale subst_args)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseRows (V U : QBody) (a b e : ZT n) (K N v u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    basisRow V U (liftZ a) (liftZ b) (liftZ e) (Syn.shift K) (Syn.shift N) (Syn.shift N)
      (var 0) (var 0) (Syn.shift v) (Syn.shift u))

def adjointRow (U V G H : QBody) (a b : ZT n) (K N u v g h i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    congr (product (conjugateTranspose U) G (liftZ a) (liftZ b) (Syn.shift N)
        (Syn.shift i) (var 0) (conjArgs (liftZ b) (Syn.shift u)) (Syn.shift g))
      (product H V (liftZ a) (liftZ b) (Syn.shift N) (Syn.shift i) (var 0)
        (Syn.shift h) (Syn.shift v)) (Syn.shift K))

def adjointMod (U V G H : QBody) (a b : ZT n) (K N u v g h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    adjointRow U V G H (liftZ a) (liftZ b) (Syn.shift K) (Syn.shift N)
      (Syn.shift u) (Syn.shift v) (Syn.shift g) (Syn.shift h) (var 0))

ipra_subst inverseRows [subst_basisRow,liftZ,ZT.subst_up_shift]
ipra_subst adjointRow [congr,product,sum,termArgs,subst_remainder,ZB.subst_sum,
  subst_args,subst_pairT,subst_conjArgs,liftZ,ZT.subst_up_shift]
ipra_subst adjointMod [subst_adjointRow,liftZ,ZT.subst_up_shift]

theorem selector_symm (e : ZT n) (i j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (selector e i j) (selector e j i) := by
  refine .andI ?_ (ZT.eq_refl _)
  ipra_zlc [selector] ZT.toZ Γ e * ZT.ofNat_congr (eqb_comm j i)

/-- Read the same scaled identity by columns. -/
theorem inverse_column (V U : QBody) (a b e : ZT n) (K N v u j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] lt j N)
    (inverse : Γ ⊢[PRAAx] inverseRows V U a b e K N v u) :
    Γ ⊢[PRAAx] basisColumn V U a b e K N j j v u := by
  unfold basisColumn
  ipra_enter [_hi] with [hk,hj]
  have r := basis_row_at V U _ _ _ _ _ _ _ _ _ _ _ inverse.allImpOpen hj
  exact congr_trans r (congr_of_eq hk (selector_symm _ _ _))

theorem gram_entry (U V G H : QBody) (a b e : ZT n) (K N u v g h i j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] lt j N)
    (inverse : Γ ⊢[PRAAx] inverseRows V U a b e K N v u)
    (adjoint : Γ ⊢[PRAAx] adjointRow U V G H a b K N u v g h i) :
    Γ ⊢[PRAAx] congr ((pullback U G).cell i j (pullbackArgs a b N u g))
      (scale e (H.cell i j h)) K := by
  have lhs := qt_trans (Γ := Γ) (pullback_at U G a b N i j u g)
    (product_assoc (conjugateTranspose U) G U a b N N i j (conjArgs b u) g u)
  have rhs := column_basis_product H V U a b e K N i j j h v u hk hj
    (inverse_column V U a b e K N v u j hk hj inverse)
  refine congr_trans (congr_of_eq hk lhs) (congr_trans ?_
    (congr_trans (congr_symm (congr_of_eq hk (product_assoc H V U a b N N i j h v u))) rhs))
  refine product_mod_left _ _ _ _ _ _ _ _ _ _ _ _ _ hk ?_
  ipra_enter [_hk] with [hk] using [mulArgs,subst_args,subst_pairT,subst_conjArgs]
  ipra_scope k sh Δ
  have p := mul_at (Γ := Δ) (conjugateTranspose U) G (liftZ a) (liftZ b) (sh N)
    (sh i) k (conjArgs (liftZ b) (sh u)) (sh g)
  exact congr_trans (congr_of_eq hk p)
    (congr_trans adjoint.allImpOpen (congr_symm (congr_of_eq hk (mul_at H V _ _ _ _ _ _ _))))

theorem gram_of_inverse (U V G H : QBody) (a b e : ZT n) (K N u v g h : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (inverse : Γ ⊢[PRAAx] inverseRows V U a b e K N v u)
    (adjoint : Γ ⊢[PRAAx] adjointMod U V G H a b K N u v g h) :
    Γ ⊢[PRAAx] scaledCongr (pullback U G) H e K N (pullbackArgs a b N u g) h := by
  unfold scaledCongr
  ipra_enter [_hi] with [hk,inverse] using [subst_inverseRows,subst_pullbackArgs]
  have row := adjoint.allImpOpen
  ipra_enter [hj] with [hk,inverse,row] using [subst_inverseRows,subst_adjointRow,subst_pullbackArgs]
  exact gram_entry U V G H _ _ _ _ _ _ _ _ _ _ _ hk hj inverse row

#print axioms subst_inverseRows
#print axioms subst_adjointRow
#print axioms subst_adjointMod
#print axioms selector_symm
#print axioms inverse_column
#print axioms gram_entry
#print axioms gram_of_inverse

end LeanProofs.IPRA.QBody
