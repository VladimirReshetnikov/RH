import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.Algebra.QuadraticMatrixMod

/-! # Norm with two quadratic generators

Adjoin ω satisfying ω² = ω − 1 to a quadratic order S. Conjugate
on S and send ω to 1 − ω. For A + Bω the two coordinates of the
product with its conjugate are
A(Ā + B̄) + B B̄ and BĀ − A B̄.
On either quadratic suborder this is the ordinary scalar norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Algebra.QuadraticTensorNorm

open_ipra
open HermitianForms (norm mul_conj)
open LeanProofs.IPRA.QBody (congr_of_eq congr_trans)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantTerm (T : PTm n) (A B : QT n) :=
  let m := QT.mul (-ZT.ofNat T) (ZT.ofNat one)
  let c := QT.conj (ZT.ofNat one)
  QT.add (m A (QT.add (c A) (c B))) (m B (c B))

def linearTerm (T : PTm n) (A B : QT n) :=
  let m := QT.mul (-ZT.ofNat T) (ZT.ofNat one)
  let c := QT.conj (ZT.ofNat one)
  QT.sub (m B (c A)) (m A (c B))

def normValue (T K : PTm n) (A B : QT n) (e : ZT n) :=
  QBody.congr (constantTerm T A B) (QT.ofInt e) K ⋏ QBody.congr (linearTerm T A B) QT.zero K

theorem of_eq {T K : PTm n} {A B C D : QT n} {e f : ZT n}
    (hk : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] QT.eqFm A C) (hb : Γ ⊢[PRAAx] QT.eqFm B D)
    (he : Γ ⊢[PRAAx] ZT.eq f e) (h : Γ ⊢[PRAAx] normValue T K C D e) :
    Γ ⊢[PRAAx] normValue T K A B f := by
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  refine .andI (congr_trans (congr_of_eq hk ?_) (congr_trans h.andE₁
    (.andI (remainder_congr hk he).eqSymm (.eqRefl _))))
    (congr_trans (congr_of_eq hk ?_) h.andE₂) <;> apply QT.derive a b <;>
    simp [constantTerm,linearTerm,QT.toQ_eq a b ha,QT.toQ_eq a b hb,a,b]

private theorem transfer (T K : PTm n) (A B : QT n) (c e : ZT n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] remainder c K ≐ remainder e K)
    (h₁ : Γ ⊢[PRAAx] QT.eqFm (constantTerm T A B) (QT.ofInt c))
    (h₂ : Γ ⊢[PRAAx] QT.eqFm (linearTerm T A B) QT.zero) :
    Γ ⊢[PRAAx] normValue T K A B e :=
  .andI (congr_trans (congr_of_eq hk h₁) (.andI h (.eqRefl _))) (congr_of_eq hk h₂)

theorem left (T K : PTm n) (A B v : QT n) (e : ZT n)
    (hk : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] QT.eqFm A v) (hb : Γ ⊢[PRAAx] QT.eqFm B QT.zero)
    (h : Γ ⊢[PRAAx] remainder (norm (-ZT.ofNat T) (ZT.ofNat one) v) K ≐ remainder e K) :
    Γ ⊢[PRAAx] normValue T K A B e := by
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  refine transfer T K A B _ e hk h ?_ ?_ <;> apply QT.derive a b
  · rw [← QT.toQ_eq a b (mul_conj a b v)]
    simp [constantTerm,QT.toQ_eq a b ha,QT.toQ_eq a b hb,a,b]
  · simp [linearTerm,QT.toQ_eq a b hb,a,b]

theorem right (T K : PTm n) (A B v : QT n) (e : ZT n)
    (hk : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] QT.eqFm A (QT.ofInt v.re))
    (hb : Γ ⊢[PRAAx] QT.eqFm B (QT.ofInt v.im))
    (h : Γ ⊢[PRAAx] remainder (norm (-ZT.ofNat one) (ZT.ofNat one) v) K ≐ remainder e K) :
    Γ ⊢[PRAAx] normValue T K A B e := by
  refine transfer T K A B _ e hk h ?_ ?_ <;> refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [constantTerm,linearTerm,QT.mul,QT.conj,QT.add,QT.sub,norm,ZT.toZ_mul,ZT.toZ_add,
      ZT.toZ_sub,ZT.toZ_neg,ZT.toZ_eq ha.andE₁,ZT.toZ_eq ha.andE₂,ZT.toZ_eq hb.andE₁,
      ZT.toZ_eq hb.andE₂] <;>
    simp [QT.ofInt,QT.zero,ZT.toZ_natLit,ZT.toZ_ofNat] <;> ring

theorem norm_one (T K : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] normValue T K QT.one QT.zero (ZT.ofNat one) := by
  refine left T K _ _ QT.one _ hk (.andI (.eqRefl _) (.eqRefl _))
    (.andI (.eqRefl _) (.eqRefl _)) (remainder_congr hk ?_)
  apply ZT.derive
  simp [norm,QT.one,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_natLit,ZT.toZ_ofNat]

#print axioms of_eq
#print axioms norm_one
#print axioms left
#print axioms right

end LeanProofs.IPRA.Algebra.QuadraticTensorNorm
