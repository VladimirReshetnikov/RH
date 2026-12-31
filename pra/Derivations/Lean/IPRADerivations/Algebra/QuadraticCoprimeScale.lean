import IPRADerivations.Algebra.QuadraticFraction

/-! # Cancelling a scalar coprime to the test modulus

The same Bézout coefficients cancel the scalar on both coordinates.
The principal test uses an arbitrary positive modulus, independently
of the norm of the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open LeanProofs.IPRA.Foundations.SignedBezout (u v combination)
open LeanProofs.IPRA.IntOrder (zabs_ofNat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_of_coprime_scale (z y : QT n) (P Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd P Q ≐ one)
    (e : Γ ⊢[PRAAx] QT.eqFm (scale (ZT.ofNat P) z) (scale (ZT.ofNat Q) y)) :
    Γ ⊢[PRAAx] integral z Q := by
  have eg := (Gcd.congrGcd (.eqRefl P) (zabs_ofNat (Γ := Γ) Q)).eqTrans hc
  have h := ZT.eq_trans (combination (Γ := Γ) P (ZT.ofNat Q)) (ZT.ofNat_congr eg)
  refine integral_of_scale z (QT.add (scale (u P (ZT.ofNat Q)) y) (scale (v P (ZT.ofNat Q)) z))
    Q hq (.andI ?_ ?_)
  · ipra_zlc [scale,QT.add] ZT.toZ Γ (u P (ZT.ofNat Q)) * e.andE₁ - ZT.toZ Γ z.re * h
  · ipra_zlc [scale,QT.add] ZT.toZ Γ (u P (ZT.ofNat Q)) * e.andE₂ - ZT.toZ Γ z.im * h

theorem cancel_coprime_scale (a b : ZT n) (η z : QT n) (P Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd P Q ≐ one)
    (h : Γ ⊢[PRAAx] test a b η (scale (ZT.ofNat P) z) Q) :
    Γ ⊢[PRAAx] test a b η z Q := by
  let w := QT.mul a b (QT.conj b η) (scale (ZT.ofNat P) z)
  have e := scale_divide w Q hq h
  refine integral_of_coprime_scale (QT.mul a b (QT.conj b η) z) (divide w Q) P Q hq hc (.andI ?_ ?_)
  · ipra_zlc [scale,w,QT.mul] e.andE₁
  · ipra_zlc [scale,w,QT.mul] e.andE₂

#print axioms integral_of_coprime_scale
#print axioms cancel_coprime_scale

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
