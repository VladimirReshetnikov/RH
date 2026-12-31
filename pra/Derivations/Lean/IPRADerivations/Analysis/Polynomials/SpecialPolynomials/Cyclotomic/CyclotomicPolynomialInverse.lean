import IPRADerivations.Algebra.QuadraticDiagonalSelector
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameInverse

/-! # Checking an inverse in polynomial coordinates

Testing a product on the constant vector in every block is
sufficient. To test it at the l-th power, move that power to
the output, where it sends the constant vector to the l-th
unit vector in the same block. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm mulArgs mul_at product_right twoSided intertwines_mul basisColumn
    subst_basisColumn recover_column selector diagonal diagonalArgs congr_trans congr_of_eq
    column_basis_product diagonal_selector)
open CyclotomicPowerMatrix (powerMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseColumns (R A : QBody) (a b e : ZT n) (P U V x K p : PTm n) :=
  let z := pairT p (frameArgs P U V x)
  let w := pairT p (frameArgs P V U x)
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    basisColumn (target R) (source A) (liftZ a) (liftZ b) (liftZ e) (Syn.shift K)
      (Syn.shift (U*phi P)) (var 0) (var 0*Syn.shift (phi P)+zero) (Syn.shift z) (Syn.shift w))

ipra_subst inverseColumns [subst_basisColumn,frameArgs,subst_pairT,phi,liftZ,ZT.subst_up_shift]

theorem inverse_column (R A : QBody) (a b e : ZT n) (P U V x K p j : PTm n)
    (g : Γ ⊢[PRAAx] inverseColumns R A a b e P U V x K p) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] basisColumn (target R) (source A) a b e K (U*phi P) j (j*phi P+zero)
      (pairT p (frameArgs P U V x)) (pairT p (frameArgs P V U x)) := by
  ipra_elim g at j with [hj] using [inverseColumns,subst_basisColumn,liftZ,ZT.subst_inst_shift]

theorem source_product (X R A : QBody) (a b : ZT n) (P U V x p s j z y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] QT.eqFm (twoSided X R (target A) a b (U*phi P) (U*phi P) s (j*phi P+zero)
      z y (pairT p (frameArgs P U V x)))
      (twoSided X R (source A) a b (U*phi P) (U*phi P) s j z y (pairT p (frameArgs P V U x))) := by
  refine product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hp] using [frameArgs,mulArgs,subst_args,subst_pairT,phi]
  refine qt_trans (mul_at R (target A) (liftZ a) (liftZ b) _ _ _ _ _) (qt_trans ?_
    (qt_symm (mul_at R (source A) (liftZ a) (liftZ b) _ _ _ _ _)))
  refine product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hr] with [hp] using [subst_pairT,phi]
  exact qt_symm (source_full A _ _ _ _ _ _ _ hp hr)

theorem inverse_coefficient (R A : QBody) (a b e : ZT n) (P U V x K p i j h l : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P))
    (g : Γ ⊢[PRAAx] inverseColumns R A a b e P U V x K p) :
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] QBody.congr (QBody.product (target R) (target A) a b (U*phi P)
      (i*phi P+h) (j*phi P+l) z z) (selector e (i*phi P+h) (j*phi P+l)) K := by
  intro z
  let S := diagonal powerMatrix
  let w := diagonalArgs (phi P) (pairT l P)
  let s := i*phi P+h
  have u := target_respects R a b P U V l x p hp hl
  have v := target_respects A a b P U V l x p hp hl
  have r := recover_column powerMatrix ((target R).mul (target A)) a b U U (phi P)
    (pairT l P) (mulArgs a b (U*phi P) z z) s j l (Order.mul_add_lt_mul hi hh) hj hl
    (intertwines_mul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u v) (by
      ipra_enter [ht] with [hp,hl] using [phi,subst_pairT]
      exact first_column _ _ _ hp hl ht)
  have d := source_product S (target R) A a b P U V x p s j w z hp
  have c := column_basis_product S (target R) (source A) a b e K (U*phi P) s j (j*phi P+zero)
    w z (pairT p (frameArgs P V U x)) hk (Order.mul_add_lt_mul hj (le_trans (Common.one_le_succ _) hl))
    (inverse_column R A _ _ _ _ _ _ _ _ _ _ g hj)
  have q := diagonal_selector powerMatrix e _ _ i h j l hh hl (first_column P l h hp hl hh)
  exact congr_trans (congr_of_eq hk (qt_symm (mul_at _ _ _ _ _ _ _ _ _)))
    (congr_trans (congr_of_eq hk (qt_trans (qt_symm r) d)) (congr_trans c (congr_of_eq hk q)))

#print axioms inverse_column
#print axioms source_product
#print axioms inverse_coefficient

end LeanProofs.IPRA.Analysis.CyclotomicFrame
