import IPRADerivations.Algebra.QuadraticBinomialDiagonal
import IPRADerivations.Foundations.SignedRowMajor
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMatrixBlocks
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSixthRoot

/-! # Adjoint of a binomial in a primitive sixth root

For w = Z^d and P = 6d, inversion sends w to 1 − w. Thus taking
the adjoint of A + Bw conjugates its coefficients and changes the
coefficient pair to (conj A + conj B, −conj B). -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ scale)
open LeanProofs.IPRA.QBody (twoTerms product_column_two conjugateTranspose
  conjugate_transpose_at conjArgs qt_trans pairDiagonal pair_at pair_flip flatten_two qt_symm val)
open CyclotomicPowerMatrix (inversePowers inverse_powers_at inverse_power
  coefficient_delta subst_coefficient sixth_root)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem conjugate_terms {A B C : QT n} {d e k : PTm n}
    (g : Γ ⊢[PRAAx] QT.eqFm C (twoTerms A B d e k)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj (ZT.ofNat one) C)
      (twoTerms (QT.conj (ZT.ofNat one) A) (QT.conj (ZT.ofNat one) B) d e k) := by
  refine .andI ?_ ?_
  · ipra_zlc [QT.conj,twoTerms,QT.add,scale] g.andE₁ + g.andE₂
  · ipra_zlc [QT.conj,twoTerms,QT.add,scale] -g.andE₂

private theorem inverse_two (A B : QT n) (P d h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (he : Γ ⊢[PRAAx] P ≐ num 6*d)
    (hd : Γ ⊢[PRAAx] lt d (phi P)) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      (QT.add (QT.mul (ZT.ofNat zero) (ZT.ofNat one) (inversePowers.cell h zero P) A)
        (QT.mul (ZT.ofNat zero) (ZT.ofNat one) (inversePowers.cell h d P) B))
      (twoTerms (QT.add A B) (QT.neg B) zero d h) := by
  have hz := le_trans (Common.one_le_succ _) hd
  have z := inverse_power P h zero hp hh hz
  ipra_rw [add_zero (monus P zero)] at z using [ZT.subst_eq,subst_coefficient]
  have a := inverse_powers_at (Γ := Γ) P h zero
  have b := inverse_powers_at (Γ := Γ) P h d
  have u : Γ ⊢[PRAAx] ZT.eq (inversePowers.cell h zero P).re (ZT.ofNat (eqb h zero)) :=
    ZT.eq_trans a.andE₁ z
  have v : Γ ⊢[PRAAx] ZT.eq (inversePowers.cell h d P).re
      (ZT.ofNat (eqb h zero) - ZT.ofNat (eqb h d)) := by
    ipra_zlc b.andE₁ + (sixth_root hp he hh).andE₂ + coefficient_delta P h zero hp hh hz -
      coefficient_delta P h d hp hh hd
  refine .andI ?_ ?_
  · ipra_zlc [twoTerms,QT.add,QT.mul,QT.neg,scale] ZT.toZ Γ A.re * u + ZT.toZ Γ B.re * v
  · ipra_zlc [twoTerms,QT.add,QT.mul,QT.neg,scale] ZT.toZ Γ A.im * u + ZT.toZ Γ B.im * v +
      ZT.toZ Γ (A.re+A.im) * a.andE₂ + ZT.toZ Γ (B.re+B.im) * b.andE₂

theorem adjoint_two (X : QBody) (order size : PTm 2) (P U x p i j h d : PTm n) (A B : QT n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hj : Γ ⊢[PRAAx] lt j U) (hp : Γ ⊢[PRAAx] le one P)
    (he : Γ ⊢[PRAAx] P ≐ num 6*d) (hd : Γ ⊢[PRAAx] lt d (phi P))
    (hh : Γ ⊢[PRAAx] lt h (phi P))
    (g : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi P)) ⟶
      QT.eqFm (X.cell (Syn.shift (j*U+i)) (var 0) (Syn.shift (pairT p x)))
        (twoTerms (liftQ A) (liftQ B) zero (Syn.shift d) (var 0)))) :
    Γ ⊢[PRAAx] QT.eqFm ((adjoint X order size).cell (i*U+j) h (pairT p x))
      (twoTerms (QT.add (QT.conj (ZT.ofNat one) A) (QT.conj (ZT.ofNat one) B))
        (QT.neg (QT.conj (ZT.ofNat one) B)) zero d h) := by
  refine qt_trans (adjoint_at X order size P U x p i j h ho hu hj) ?_
  refine qt_trans (product_column_two inversePowers (conjugateTranspose X)
    (ZT.ofNat zero) (ZT.ofNat one) (QT.conj (ZT.ofNat one) A) (QT.conj (ZT.ofNat one) B)
    (phi P) h (j*U+i) zero d P (conjArgs (ZT.ofNat one) (pairT p x))
    (le_trans (Common.one_le_succ _) hd) hd (.allImpI ?_)) (inverse_two _ _ P d h hp he hd hh)
  have entry := qt_trans (conjugate_transpose_at X (ZT.ofNat one)
    (Syn.shift (j*U+i)) (var 0) (Syn.shift (pairT p x))) (conjugate_terms g.allImpOpen)
  have shift_args (y : PTm n) : Syn.shift (conjArgs (ZT.ofNat one) y) =
      conjArgs (ZT.ofNat one) (Syn.shift y) := by
    simp only [conjArgs,Syn.shift,subst_pairT,ZT.ofNat,one,PTm.subst_succ,PTm.subst_zero]
  rw [shift_args]
  simpa only [liftQ,liftZ,QT.conj,ZT.subst_add,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat,
    Syn.shift,one,PTm.subst_succ,PTm.subst_zero] using entry

private theorem adjoint_scale (A B : QT n) (e : ZT n) (d h : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm
      (twoTerms (QT.add (QT.conj (ZT.ofNat one) (scale e A)) (QT.conj (ZT.ofNat one) (scale e B)))
        (QT.neg (QT.conj (ZT.ofNat one) (scale e B))) zero d h)
      (twoTerms (scale e (QT.add (QT.conj (ZT.ofNat one) A) (QT.conj (ZT.ofNat one) B)))
        (scale e (QT.neg (QT.conj (ZT.ofNat one) B))) zero d h) := by
  refine .andI ?_ ?_ <;> ipra_lc [twoTerms,scale,QT.add,QT.conj,QT.neg]

theorem source_adjoint_pair (A B : QBody) (order size offset : PTm 2) (P U V d p x s j : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (he : Γ ⊢[PRAAx] inst2 offset zero x ≐ d) (hp : Γ ⊢[PRAAx] le one P)
    (h6 : Γ ⊢[PRAAx] P ≐ num 6*d) (hd : Γ ⊢[PRAAx] lt d (phi P))
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((source (adjoint (pairDiagonal A B size offset) order size)).cell s j
      (pairT p (frameArgs P V U x)))
      (twoTerms (QT.add (QT.conj (ZT.ofNat one) (A.val j (pairT p x)))
        (QT.conj (ZT.ofNat one) (B.val j (pairT p x))))
        (QT.neg (QT.conj (ZT.ofNat one) (B.val j (pairT p x)))) (j*phi P+zero) (j*phi P+d) s) := by
  have r := ZB.rowMajor_index U (phi P) s hs
  have hi := r.andE₁
  have hh := r.andE₂.andE₁
  let i := quo s (phi P)
  let e := ZT.ofNat (eqb i j)
  have q := adjoint_two (pairDiagonal A B size offset) order size P U x p i j _ d
    (scale e (A.val j (pairT p x))) (scale e (B.val j (pairT p x))) ho hu hj hp h6 hd hh (by
      ipra_enter [_hk] with [hu,he,hi] using [liftQ,liftZ,val,scale,e,i,ZT.subst_mul,ZT.subst_ofNat,
        ZB.subst_val,subst_pairT,subst_inst2,subst_eqb,phi,quo,subst_ap2]
      exact qt_trans (pair_at A B size offset _ _ _ _ _ _ _ hu he hi) (pair_flip A B _ _ _ _ _))
  refine qt_trans ((source _).cell_congr _ r.andE₂.andE₂ (.eqRefl j))
    (qt_trans ?_ (qt_symm (QBody.two_terms_index _ _ _ _ r.andE₂.andE₂)))
  exact qt_trans (source_at _ P V U x p i j _ hh)
    (qt_trans q (qt_trans (adjoint_scale _ _ e d _) (flatten_two _ _ _ i j _ _ hh hd)))

#print axioms adjoint_two
#print axioms source_adjoint_pair

end LeanProofs.IPRA.Analysis.CyclotomicFrame
