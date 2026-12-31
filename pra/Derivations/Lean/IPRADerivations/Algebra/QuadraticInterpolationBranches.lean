import IPRADerivations.Algebra.QuadraticInterpolation

/-! # The two branches of quadratic interpolation

Multiplying the interpolated value by 1 − e or e selects the corresponding
summand modulo K. Each error is a multiple of e² − e. Reassembling the
summands uses only closure of the principal test under linear combinations. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem test_add (a b : ZT n) (π x y z : QT n) (K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hz : Γ ⊢[PRAAx] QT.eqFm z (QT.add x y))
    (tx : Γ ⊢[PRAAx] test a b π x K) (ty : Γ ⊢[PRAAx] test a b π y K) :
    Γ ⊢[PRAAx] test a b π z K := by
  refine (test_congr a b π z _ K hk ?_).iffMpr (test_add_mul a b π x y QT.one K hk tx ty)
  refine QT.derive a b ?_
  simp only [QT.toQ_eq a b hz,QT.toQ_add,QT.toQ_mul,QT.toQ_one]
  ring

theorem test_mod_multiple (a b : ZT n) (π u v t d : QT n) (K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] integral d K)
    (h : Γ ⊢[PRAAx] QT.eqFm (QT.sub u v) (QT.mul a b t d)) :
    Γ ⊢[PRAAx] Fm.iff (test a b π u K) (test a b π v K) := by
  let w := QT.mul a b t (divide d K)
  have e := scale_divide d K hk hd
  refine test_mod a b π u v K hk (same_residue K _ _ w.re hk ?_) (same_residue K _ _ w.im hk ?_)
  · ipra_zlc [w,QT.mul,QT.sub,scale] h.andE₁ + ZT.toZ Γ t.re * e.andE₁ +
      ZT.toZ Γ (a*t.im) * e.andE₂
  · ipra_zlc [w,QT.mul,QT.sub,scale] h.andE₂ + ZT.toZ Γ t.im * e.andE₁ +
      ZT.toZ Γ (t.re+b*t.im) * e.andE₂

theorem mix_left (a b : ZT n) (π e x j y : QT n) (K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (he : Γ ⊢[PRAAx] integral (QT.sub (QT.mul a b e e) e) K)
    (hy : Γ ⊢[PRAAx] QT.eqFm y (mix a b e x j))
    (ty : Γ ⊢[PRAAx] test a b π y K) :
    Γ ⊢[PRAAx] test a b π (QT.mul a b (QT.sub QT.one e) x) K := by
  have h := test_add_mul a b π y y (QT.neg e) K hk ty ty
  refine (test_mod_multiple a b π _ _ (QT.sub x j) _ K hk he ?_).iffMp h
  refine QT.derive a b ?_
  simp only [QT.toQ_eq a b hy,mix,QT.toQ_add,QT.toQ_mul,QT.toQ_sub,QT.toQ_neg,QT.toQ_one]
  ring

theorem mix_right (a b : ZT n) (π e x j y : QT n) (K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (he : Γ ⊢[PRAAx] integral (QT.sub (QT.mul a b e e) e) K)
    (hy : Γ ⊢[PRAAx] QT.eqFm y (mix a b e x j))
    (ty : Γ ⊢[PRAAx] test a b π y K) :
    Γ ⊢[PRAAx] test a b π (QT.mul a b e j) K := by
  have h := test_add_mul a b π y y (QT.sub e QT.one) K hk ty ty
  refine (test_mod_multiple a b π _ _ (QT.sub j x) _ K hk he ?_).iffMp h
  refine QT.derive a b ?_
  simp only [QT.toQ_eq a b hy,mix,QT.toQ_add,QT.toQ_mul,QT.toQ_sub,QT.toQ_one]
  ring

theorem mix_intro (a b : ZT n) (π e x j y : QT n) (K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (hy : Γ ⊢[PRAAx] QT.eqFm y (mix a b e x j))
    (tl : Γ ⊢[PRAAx] test a b π (QT.mul a b (QT.sub QT.one e) x) K)
    (tj : Γ ⊢[PRAAx] test a b π j K) :
    Γ ⊢[PRAAx] test a b π y K := by
  refine (test_congr a b π y _ K hk ?_).iffMpr (test_add_mul a b π _ j e K hk tl tj)
  refine QT.derive a b ?_
  simp only [QT.toQ_eq a b hy,mix,QT.toQ_add,QT.toQ_mul,QT.toQ_sub,QT.toQ_one]
  ring

#print axioms test_add
#print axioms test_mod_multiple
#print axioms mix_left
#print axioms mix_right
#print axioms mix_intro

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
