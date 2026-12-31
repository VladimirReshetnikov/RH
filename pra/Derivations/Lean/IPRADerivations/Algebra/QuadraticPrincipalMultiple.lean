import IPRADerivations.Algebra.QuadraticFractionRows
import IPRADerivations.Algebra.QuadraticResidueLift
import IPRADerivations.Foundations.SignedActionMultiple

/-! # Cancelling a common factor of a quadratic column and its test modulus

The conjugate product is linear in the tested column. Cancellation therefore
needs only positivity of the two factors, independently of the norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (zero_multiple_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem test_multiple (a b : ZT n) (η u v : QT n) (H K : PTm n)
    (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] ZT.eq u.re (ZT.ofNat H * v.re))
    (hi : Γ ⊢[PRAAx] ZT.eq u.im (ZT.ofNat H * v.im)) :
    Γ ⊢[PRAAx] Fm.iff (test a b η u (H*K)) (test a b η v K) := by
  refine .iffAnd (zero_multiple_iff hh hk ?_) (zero_multiple_iff hh hk ?_)
  · ipra_zlc [QT.mul] ZT.toZ Γ (QT.conj b η).re * hr +
      ZT.toZ Γ (a * (QT.conj b η).im) * hi
  · ipra_zlc [QT.mul,QT.conj] ZT.toZ Γ η.re * hi - ZT.toZ Γ η.im * hr

theorem cancel_principal (a b : ZT n) (η z : QT n) (H K : PTm n)
    (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] test a b η (scale (ZT.ofNat H) z) (H*K)) :
    Γ ⊢[PRAAx] test a b η z K :=
  (test_multiple a b η (scale (ZT.ofNat H) z) z H K hh hk
    (ZT.eq_refl _) (ZT.eq_refl _)).iffMp h

theorem principal_multiple (f g r s : ZB) (a b : ZT n) (η : QT n) (H K N x y : PTm n)
    (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] ZB.multiple f r N x y (ZT.ofNat H))
    (hi : Γ ⊢[PRAAx] ZB.multiple g s N x y (ZT.ofNat H)) :
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit f g a b η (H*K) N x))
      (le one (principalBit r s a b η K N y)) := by
  have e := hr.allImpOpen
  have d := hi.allImpOpen
  simp only [ZT.subst_ofNat] at e d
  have t := test_multiple (liftZ a) (liftZ b) (liftQ η) (entry f g (var 0) (Syn.shift x))
    (entry r s (var 0) (Syn.shift y)) _ _ (Order.shift_one_le hh).wk (Order.shift_one_le hk).wk e d
  have equiv := Prf.allImpI t
  refine (column_test f g a b η _ N x (Common.one_le_mul _ _ hh hk)).iffTrans
    (Prf.iffTrans ?_ (column_test r s a b η K N y hk).iffSymm)
  rw [show Syn.shift (H*K) = Syn.shift H * Syn.shift K from PTm.subst_mul _ _ _]
  exact .iffI (.impI (.allImpI (equiv.wk.allImpOpen.iffMp Prf.hyp0.allImpOpen)))
    (.impI (.allImpI (equiv.wk.allImpOpen.iffMpr Prf.hyp0.allImpOpen)))

/-- A positive test at H times the norm supplies the exact factors for both rows. -/
theorem principal_quotients (f g : ZB) (a b : ZT n) (η : QT n) (H D N x : PTm n)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (HermitianForms.norm a b η) (ZT.ofNat D))
    (h : Γ ⊢[PRAAx] le one (principalBit f g a b η (H*D) N x)) :
    Γ ⊢[PRAAx] ZB.multiple f (ZB.quotientRow f) N x (pairT H x) (ZT.ofNat H) ⋏
      ZB.multiple g (ZB.quotientRow g) N x (pairT H x) (ZT.ofNat H) := by
  have t := ((fraction_column f g a b η D H N x hd hh hn).iffMp h).andE₁
  have u := (ZB.testDiv_join f g N N x x H hh).iffMp t
  exact .andI (ZB.multiple_of_testDiv f N x H hh u.andE₁)
    (ZB.multiple_of_testDiv g N x H hh u.andE₂)

#print axioms principal_quotients
#print axioms test_multiple
#print axioms cancel_principal
#print axioms principal_multiple

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
