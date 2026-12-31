import IPRADerivations.Algebra.QuadraticPrincipalIdeal
import IPRADerivations.Foundations.SignedBezout

/-! # Lifting a fraction at a coprime principal level

For a numerator y and denominator P coprime to M = norm π, the signed
Bézout program gives an integral lift u y of y/P modulo π. Multiplying
the lift by P gives the original residue. The zero-class test can use
the numerator directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)
open LeanProofs.IPRA.Foundations.SignedBezout (g u v combination)
open LeanProofs.IPRA.IntOrder (zabs_ofNat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (k : ZT n) (y : QT n) : QT n := ⟨k*y.re,k*y.im⟩

def fractionLift (P M : PTm n) (y : QT n) := scale (u P (ZT.ofNat M)) y

theorem test_scale (a b : ZT n) (π y : QT n) (M : PTm n) (k : ZT n)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hy : Γ ⊢[PRAAx] test a b π y M) :
    Γ ⊢[PRAAx] test a b π (scale k y) M := by
  have h := mul_of_test a b π y M hm hn hy
  refine test_of_mul a b π _ (scale k (quotient a b π y M)) M hm hn (.andI ?_ ?_)
  · ipra_zlc [QT.mul,scale] ZT.toZ Γ k * h.andE₁
  · ipra_zlc [QT.mul,scale] ZT.toZ Γ k * h.andE₂

private theorem lift_translate (a b : ZT n) (π y : QT n) (P M : PTm n)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hc : Γ ⊢[PRAAx] gcd P M ≐ one) :
    let w := scale (-(v P (ZT.ofNat M))) (QT.mul a b (QT.conj b π) y)
    Γ ⊢[PRAAx] QT.eqFm (scale (ZT.ofNat P) (fractionLift P M y)) (QT.add y (QT.mul a b π w)) := by
  have eg := (Gcd.congrGcd (.eqRefl P) (zabs_ofNat (Γ := Γ) M)).eqTrans hc
  have h := ZT.eq_trans (combination (Γ := Γ) P (ZT.ofNat M)) (ZT.ofNat_congr eg)
  refine .andI ?_ ?_
  · ipra_zlc [scale,fractionLift,QT.mul,QT.conj,QT.add,norm]
      ZT.toZ Γ y.re * h + ZT.toZ Γ (v P (ZT.ofNat M)*y.re) * hn
  · ipra_zlc [scale,fractionLift,QT.mul,QT.conj,QT.add,norm]
      ZT.toZ Γ y.im * h + ZT.toZ Γ (v P (ZT.ofNat M)*y.im) * hn

def liftLaw (a b : ZT n) (π y : QT n) (P M : PTm n) :=
  let z := fractionLift P M y
  sameResidue a b π (scale (ZT.ofNat P) z) y M ⋏ Fm.iff (test a b π y M) (test a b π z M)

theorem fraction_lift (a b : ZT n) (π y : QT n) (P M : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hc : Γ ⊢[PRAAx] gcd P M ≐ one) :
    Γ ⊢[PRAAx] liftLaw a b π y P M := by
  have h := lift_translate a b π y P M hn hc
  have e := test_translate_iff _ _ _ _ _ _ _ hm hn h
  exact .andI (residue_translate _ _ _ _ _ _ _ hm hn h)
    (.iffI (.impI (test_scale _ _ _ _ _ _ hm.wk hn.wk Prf.hyp0))
      (.impI (e.wk.iffMp (test_scale _ _ _ _ _ _ hm.wk hn.wk Prf.hyp0))))

#print axioms test_scale
#print axioms fraction_lift

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
