import IPRADerivations.Algebra.QuadraticImageCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerComparison

/-! # Assembling a quadratic row product from local inputs

Each prime supplies both the quadratic vector and the quadratic weights.
If the two coordinates of a proposed value match these products at every
prime power, they match the product of the assembled inputs modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (image image_mod pairDot liftQ liftZ)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchesImage (f g r s : ZB) (a b : ZT n) (v : QT n) (K N x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    let D := primePart (var 0) (Syn.shift K)
    let u := image f g r s (liftZ a) (liftZ b) (Syn.shift N)
      (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift y))
    remainder (liftZ v.re) D ≐ remainder u.re D ⋏ remainder (liftZ v.im) D ≐ remainder u.im D)

theorem detect_quadratic (v u : QT n) (K : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
      let D := primePart (var 0) (Syn.shift K)
      remainder (liftQ v).re D ≐ remainder (liftQ u).re D ⋏
      remainder (liftQ v).im D ≐ remainder (liftQ u).im D)) :
    Γ ⊢[PRAAx] remainder v.re K ≐ remainder u.re K ⋏ remainder v.im K ≐ remainder u.im K :=
  .andI (detect_signed _ _ _ hk (.allImpI (.impI (h.allImpOpen.wk.impE Prf.hyp0).andE₁)))
    (detect_signed _ _ _ hk (.allImpI (.impI (h.allImpOpen.wk.impE Prf.hyp0).andE₂)))

theorem match_image (f g r s : ZB) (a b : ZT n) (v : QT n) (K N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] matchesImage f g r s a b v K N x y) :
    let u := image (patched f) (patched g) (patched r) (patched s) a b N (pairT K x) (pairT K y)
    Γ ⊢[PRAAx] remainder v.re K ≐ remainder u.re K ⋏ remainder v.im K ≐ remainder u.im K := by
  refine detect_quadratic v _ K hk ?_
  ipra_enter [hlt,hp] with [hk] using [liftQ,liftZ,image,pairDot,QT.add,QT.mul,
    ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_dot,subst_pairT]
  ipra_scope p sh Δ
  have e := image_mod (patched f) (patched g) (patched r) (patched s) f g r s
    (liftZ a) (liftZ b) _ (sh N) _ _ _ _ (part_positive p (sh K) hp)
    (patched_vector f _ (sh x) _ _ hk hp hlt) (patched_vector g _ (sh x) _ _ hk hp hlt)
    (patched_vector r _ (sh y) _ _ hk hp hlt) (patched_vector s _ (sh y) _ _ hk hp hlt)
  have t := h.allImpOpen.wk.impE hp
  exact .andI (t.andE₁.eqTrans e.andE₁.eqSymm) (t.andE₂.eqTrans e.andE₂.eqSymm)

#print axioms detect_quadratic
#print axioms match_image

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
