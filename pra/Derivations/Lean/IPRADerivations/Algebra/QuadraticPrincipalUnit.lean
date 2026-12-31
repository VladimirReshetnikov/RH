import IPRADerivations.Algebra.QuadraticCoprimeScale
import IPRADerivations.Algebra.QuadraticFractionRows

/-! # Principal tests for generators of invertible norm

For a modulus Q coprime to the norm D of η, the conjugate product
η̄ z vanishes modulo Q exactly when z does. Multiplication by η
reduces the forward implication to cancellation of D modulo Q. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_mul (a b : ZT n) (u z : QT n) (Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hz : Γ ⊢[PRAAx] integral z Q) :
    Γ ⊢[PRAAx] integral (QT.mul a b u z) Q := by
  have e := scale_divide z Q hq hz
  refine integral_of_scale _ (QT.mul a b u (divide z Q)) Q hq (.andI ?_ ?_)
  · ipra_zlc [scale,QT.mul] ZT.toZ Γ u.re * e.andE₁ + ZT.toZ Γ (a*u.im) * e.andE₂
  · ipra_zlc [scale,QT.mul] ZT.toZ Γ u.im * e.andE₁ + ZT.toZ Γ (u.re+b*u.im) * e.andE₂

theorem unit_test (a b : ZT n) (η z : QT n) (Q D : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd Q D ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (test a b η z Q) (integral z Q) := by
  refine .iffI ?_ (.impI (integral_mul a b (QT.conj b η) z Q hq.wk Prf.hyp0))
  ipra_enter [h] with [hq,hn,hc]
  let Δ := test a b η z Q :: Γ
  let w := QT.mul a b (QT.conj b η) z
  have e := scale_divide w Q hq h
  refine integral_of_coprime_scale z (QT.mul a b η (divide w Q)) D Q hq
    (Gcd.coprime_symm hc) (.andI ?_ ?_)
  · ipra_zlc [scale,w,norm,QT.mul,QT.conj] ZT.toZ Δ η.re * e.andE₁ +
      ZT.toZ Δ (a*η.im) * e.andE₂ - ZT.toZ Δ z.re * hn
  · ipra_zlc [scale,w,norm,QT.mul,QT.conj] ZT.toZ Δ η.im * e.andE₁ +
      ZT.toZ Δ (QT.conj b η).re * e.andE₂ - ZT.toZ Δ z.im * hn

theorem unit_column (f g : ZB) (a b : ZT n) (η : QT n) (Q D N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd Q D ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit f g a b η Q N x))
      (le one (integralBit f g Q N x)) := by
  have i := (ZB.testDiv_join f g N N x x Q hq).iffTrans (ZB.both_iff _ _ _ _ _ _)
  refine (column_test f g a b η Q N x hq).iffTrans
    (Prf.iffTrans (.iffAll (.iffImp (.iffRefl _) ?_)) i.iffSymm)
  exact unit_test _ _ _ _ _ _ (Order.shift_one_le hq) (shift_norm hn) (Gcd.shift_coprime hc)

#print axioms integral_mul
#print axioms unit_test
#print axioms unit_column

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
