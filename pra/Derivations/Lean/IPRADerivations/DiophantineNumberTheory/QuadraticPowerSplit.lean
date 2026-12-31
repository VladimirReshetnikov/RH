import IPRADerivations.Algebra.QuadraticInterpolationColumn
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerRows

/-! # A single principal test for a power and a linear image

For β² = β − T, let m be the returning exponent modulo K.
On a column X, the test of β^m X + (1 − β^m) JX is equivalent
to testing both β^m X and JX. The matrix J is arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (entry test test_congr principalBit principal_at column_test mixRe mixIm mixArgs subst_mixArgs
   mix_intro unmix_at liftZ liftQ rowArgs realArgs imagArgs)
open LeanProofs.IPRA.ZB (action actionArgs subst_actionArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedArgs (T K N x p : PTm n) :=
  mixArgs (-ZT.ofNat T) (ZT.ofNat one) (projector T K) x (actionArgs N p x)

ipra_subst selectedArgs [subst_mixArgs,subst_actionArgs,projector,QT.one,QT.sub,power,
  subst_powerRe,subst_powerIm,subst_returnExponent,ZT.subst_ofNat,ZT.subst_neg,
  ZT.subst_sub,ZT.subst_natLit]

def powerBit (f g : ZB) (T K N x : PTm n) (π : QT n) :=
  principalBit (leftRow f g) (rightRow f g) (-ZT.ofNat T) (ZT.ofNat one) π K N
    (args T (returnExponent T K) x)

theorem complement_entry (f g : ZB) (T K x i : PTm n) :
    let e := projector T K
    Γ ⊢[PRAAx] QT.eqFm
      (entry (leftRow f g) (rightRow f g) i (args T (returnExponent T K) x))
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (QT.sub QT.one e) (entry f g i x)) := by
  intro e
  apply QT.derive (-ZT.ofNat T) (ZT.ofNat one)
  rw [QT.toQ_eq _ _ (power_entry f g T (returnExponent T K) x i)]
  simp only [e,projector,QT.toQ_mul,QT.toQ_sub,QT.toQ_one]
  ring

theorem unmix_power_at (R f g : ZB) (T K N x p i : PTm n) (π : QT n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] le one (principalBit (mixRe f g (action R f) (action R g))
      (mixIm f g (action R f) (action R g)) (-ZT.ofNat T) (ZT.ofNat one) π K N
      (selectedArgs T K N x p))) :
    let a := -ZT.ofNat T
    let b := ZT.ofNat one
    Γ ⊢[PRAAx] test a b π (entry (leftRow f g) (rightRow f g) i (args T (returnExponent T K) x)) K ⋏
      test a b π (entry (action R f) (action R g) i (actionArgs N p x)) K := by
  have c := unmix_at R f g _ _ π _ K N x p i hk hi (projector_laws T K hk).andE₁ h
  exact .andI ((test_congr _ _ _ _ _ _ hk (complement_entry f g T K x i)).iffMpr c.andE₁) c.andE₂

theorem mix_power_at (R f g : ZB) (T K N x p i : PTm n) (π : QT n)
    (hk : Γ ⊢[PRAAx] le one K)
    (u : Γ ⊢[PRAAx] test (-ZT.ofNat T) (ZT.ofNat one) π
      (entry (leftRow f g) (rightRow f g) i (args T (returnExponent T K) x)) K)
    (v : Γ ⊢[PRAAx] test (-ZT.ofNat T) (ZT.ofNat one) π
      (entry (action R f) (action R g) i (actionArgs N p x)) K) :
    Γ ⊢[PRAAx] test (-ZT.ofNat T) (ZT.ofNat one) π
      (entry (mixRe f g (action R f) (action R g)) (mixIm f g (action R f) (action R g))
        i (selectedArgs T K N x p)) K :=
  mix_intro _ _ _ _ _ _ _ _ hk
    (LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal.mix_at f g _ _ _ _ (projector T K) x _ i)
    ((test_congr _ _ _ _ _ _ hk (complement_entry f g T K x i)).iffMp u) v

private theorem shifted_bit (f g : ZB) (a b : ZT n) (π : QT n) (K N x : PTm n)
    (h : Γ ⊢[PRAAx] le one (principalBit f g a b π K N x)) :
    Γ.map Fm.shift ⊢[PRAAx] le one (principalBit f g (liftZ a) (liftZ b) (liftQ π)
      (Syn.shift K) (Syn.shift N) (Syn.shift x)) := by
  simpa only [Fm.shift,Syn.shift,principalBit,rowArgs,realArgs,imagArgs,ZB.subst_testDiv,
    ZB.subst_joinArgs,LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal.subst_args,
    liftZ,liftQ,ZT.subst_add,ZT.subst_mul,ZT.subst_neg,PTm.subst_add,subst_le,one,
    PTm.subst_succ,PTm.subst_zero] using h.shift

theorem power_split (R f g : ZB) (T K N x p : PTm n) (π : QT n)
    (hk : Γ ⊢[PRAAx] le one K) :
    let a := -ZT.ofNat T
    let b := ZT.ofNat one
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit (mixRe f g (action R f) (action R g))
      (mixIm f g (action R f) (action R g)) a b π K N (selectedArgs T K N x p)))
      (le one (powerBit f g T K N x π) ⋏
        le one (principalBit (action R f) (action R g) a b π K N (actionArgs N p x))) := by
  intro a b
  have u := column_test (leftRow f g) (rightRow f g) a b π K N (args T (returnExponent T K) x) hk
  have v := column_test (action R f) (action R g) a b π K N (actionArgs N p x) hk
  have w := column_test (mixRe f g (action R f) (action R g))
    (mixIm f g (action R f) (action R g)) a b π K N (selectedArgs T K N x p) hk
  refine Prf.iffTrans (.iffI ?_ ?_) (Prf.iffAnd u v).iffSymm
  · ipra_enter_only [h] with [hk]
    have sh := shifted_bit _ _ _ _ _ _ _ _ h
    simp only [Syn.shift,subst_selectedArgs,a,b,liftZ,ZT.subst_neg,ZT.subst_ofNat,
      one,PTm.subst_succ,PTm.subst_zero] at sh
    have both := unmix_power_at R f g (Syn.shift T) _ _ (Syn.shift x) (Syn.shift p) (var 0)
      (liftQ π) (Order.shift_one_le hk).wk Prf.hyp0 sh.wk
    simp only [Syn.shift,subst_args,subst_returnExponent,subst_actionArgs,a,b,liftZ,
      ZT.subst_neg,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
    exact .andI (.allImpI both.andE₁) (.allImpI both.andE₂)
  · ipra_enter_only [h] with [hk,w]
    refine w.iffMpr (.allImpI ?_)
    have pu := h.andE₁.allImpOpen
    have pv := h.andE₂.allImpOpen
    simp only [Syn.shift,subst_selectedArgs,subst_args,subst_returnExponent,subst_actionArgs,a,b,
      liftZ,ZT.subst_neg,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero] at hk pu pv ⊢
    exact mix_power_at R f g _ _ _ _ _ _ _ (Order.shift_one_le hk).wk pu pv

#print axioms complement_entry
#print axioms unmix_power_at
#print axioms mix_power_at
#print axioms power_split

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
