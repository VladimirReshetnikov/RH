import IPRADerivations.Algebra.QuadraticFractionRows

/-! # Principal tests at coprime denominators

When P is coprime to the norm D of η, the test of X modulo P D
splits into integrality at P and the principal test on X modulo D.
Cancelling P from both the entry and the modulus only needs P > 0. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)
open LeanProofs.IPRA.Foundations.SignedBezout (u)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem replace_constant (π : QT n) (S T M : PTm n) (e : Γ ⊢[PRAAx] S ≐ T)
    (h : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat S) (ZT.ofNat one) π) (ZT.ofNat M)) :
    Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) π) (ZT.ofNat M) := by
  ipra_lc [HermitianForms.norm] ZT.toZ_eq h - ZT.toZ Γ (ZT.sq π.im) * natEq e

theorem cancel_principal (a b : ZT n) (η z : QT n) (P D : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b η) (ZT.ofNat D))
    (h : Γ ⊢[PRAAx] test a b η (scale (ZT.ofNat P) z) (P*D)) :
    Γ ⊢[PRAAx] test a b η z D := by
  have e := fraction_quotient a b η _ D P hd hp hn h
  have pos := Common.pos_of_one_le hp
  exact test_of_mul a b η z (quotient a b η (scale (ZT.ofNat P) z) (P*D)) D hd hn
    (.andI (ZT.cancel_pos pos e.andE₁) (ZT.cancel_pos pos e.andE₂))

/-- At a coprime level, an integral numerator and its exact quotient
represent the zero residue simultaneously. -/
theorem coprime_divide (a b : ZT n) (η z : QT n) (P D : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (hz : Γ ⊢[PRAAx] integral z P) :
    Γ ⊢[PRAAx] Fm.iff (test a b η (divide z P) D) (test a b η z D) := by
  have e := scale_divide z P hp hz
  have r := (fraction_lift a b η (divide z P) P D hd hn hc).andE₁
  have t := Prf.iffAnd (Prf.eqIff r.andE₁ (.eqRefl zero)) (Prf.eqIff r.andE₂ (.eqRefl zero))
  have m : Γ ⊢[PRAAx] QT.eqFm (fractionLift P D z)
      (scale (ZT.ofNat P) (fractionLift P D (divide z P))) := by
    refine .andI ?_ ?_
    · ipra_zlc [fractionLift,scale] ZT.toZ Γ (u P (ZT.ofNat D)) * e.andE₁
    · ipra_zlc [fractionLift,scale] ZT.toZ Γ (u P (ZT.ofNat D)) * e.andE₂
  exact t.iffSymm.iffTrans ((test_congr _ _ _ _ _ _ hd m).iffSymm.iffTrans
    (fraction_lift a b η z P D hd hn hc).andE₂.iffSymm)

theorem coprime_test (a b : ZT n) (η z : QT n) (P D : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (test a b η z (P*D)) (integral z P ⋏ test a b η z D) := by
  refine (fraction_criterion a b η z D P hd hp hn).iffTrans (.iffI ?_ ?_)
  · ipra_enter [h] with [hp,hd,hn,hc]
    exact .andI h.andE₁ ((coprime_divide _ _ _ _ _ _ hp hd hn hc h.andE₁).iffMp h.andE₂)
  · ipra_enter [h] with [hp,hd,hn,hc]
    exact .andI h.andE₁ ((coprime_divide _ _ _ _ _ _ hp hd hn hc h.andE₁).iffMpr h.andE₂)

theorem coprime_column (f g : ZB) (a b : ZT n) (η : QT n) (P D N x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit f g a b η (P*D) N x))
      (le one (integralBit f g P N x) ⋏ le one (principalBit f g a b η D N x)) := by
  have i := (ZB.testDiv_join f g N N x x P hp).iffTrans (ZB.both_iff _ _ _ _ _ _)
  have d := column_test f g a b η D N x hd
  refine (column_test f g a b η _ N x (Common.one_le_mul _ _ hp hd)).iffTrans
    (Prf.iffTrans ?_ (.iffAnd i.iffSymm d.iffSymm))
  have c := coprime_test _ _ _ (entry f g (var 0) (Syn.shift x)) _ _
    (Order.shift_one_le hp) (Order.shift_one_le hd) (shift_norm hn) (Gcd.shift_coprime hc)
  rw [show Syn.shift (P*D) = Syn.shift P * Syn.shift D from PTm.subst_mul _ _ _]
  refine (Prf.iffAll (Prf.iffImp (.iffRefl (lt (var 0) (Syn.shift N))) c)).iffTrans ?_
  exact split_all _ _ _

#print axioms replace_constant
#print axioms cancel_principal
#print axioms coprime_divide
#print axioms coprime_test
#print axioms coprime_column

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
