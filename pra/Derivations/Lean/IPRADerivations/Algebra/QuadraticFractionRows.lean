import IPRADerivations.Algebra.QuadraticFraction
import IPRADerivations.Algebra.QuadraticPrincipalRows
import IPRADerivations.Foundations.SignedDotDivisibility

/-! # Principal divisibility of a column with a common denominator

Test the two coordinates of the conjugate product modulo H times
the norm D. This checks integrality at H and principal divisibility
of the exact quotients, even when H and D share prime factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_congr)
open LeanProofs.IPRA.ZB (testDiv quotientRow quotientRow_at joinArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralBit (f g : ZB) (H N x : PTm n) :=
  testDiv (ZB.join f g) (N+N) (joinArgs N x x) H

def principalBit (f g : ZB) (a b : ZT n) (π : QT n) (D N x : PTm n) :=
  testDiv (row f g) (N+N) (rowArgs a b π N x) D

theorem subst_principalBit {m : ℕ} (σ : Fin n → PTm m) (f g : ZB)
    (a b : ZT n) (π : QT n) (D N x : PTm n) :
    Syn.subst σ (principalBit f g a b π D N x) =
      principalBit f g (a.subst σ) (b.subst σ) ⟨π.re.subst σ, π.im.subst σ⟩
        (Syn.subst σ D) (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [principalBit,rowArgs,realArgs,imagArgs,ZB.subst_testDiv,ZB.subst_joinArgs,
    subst_args,ZT.subst_add,ZT.subst_mul,ZT.subst_neg,PTm.subst_add]

theorem shift_norm {a b : ZT n} {π : QT n} {D : PTm n}
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat D)) :
    Γ.map Fm.shift ⊢[PRAAx] ZT.eq (norm (liftZ a) (liftZ b) (liftQ π)) (ZT.ofNat (Syn.shift D)) := by
  simpa [Fm.shift,Syn.shift,liftQ,liftZ,norm] using hn.shift

theorem shifted_bit (f g : ZB) (a b : ZT n) (π : QT n) (K N x : PTm n)
    (h : Γ ⊢[PRAAx] le one (principalBit f g a b π K N x)) :
    Γ.map Fm.shift ⊢[PRAAx] le one (principalBit f g (liftZ a) (liftZ b) (liftQ π)
      (Syn.shift K) (Syn.shift N) (Syn.shift x)) := by
  simpa only [Fm.shift,Syn.shift,subst_principalBit,liftZ,liftQ,subst_le,one,
    PTm.subst_succ,PTm.subst_zero] using h.shift

theorem quotient_entry (f g : ZB) (j H x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (entry (quotientRow f) (quotientRow g) j (pairT H x))
      (divide (entry f g j x) H) :=
  .andI (quotientRow_at f H x j) (quotientRow_at g H x j)

theorem test_congr (a b : ZT n) (π u v : QT n) (D : PTm n)
    (hp : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] QT.eqFm u v) :
    Γ ⊢[PRAAx] Fm.iff (test a b π u D) (test a b π v D) := by
  refine .iffAnd (.eqIff (remainder_congr hp ?_) (.eqRefl _))
    (.eqIff (remainder_congr hp ?_) (.eqRefl _))
  · ipra_zlc [QT.mul] ZT.toZ Γ (QT.conj b π).re * h.andE₁ +
      ZT.toZ Γ (a * (QT.conj b π).im) * h.andE₂
  · ipra_zlc [QT.mul,QT.conj] ZT.toZ Γ π.re * h.andE₂ - ZT.toZ Γ π.im * h.andE₁

theorem split_all (p q r : Fm PTm (n+1)) :
    Γ ⊢[PRAAx] Fm.iff (Fm.all (p ⟶ q ⋏ r)) (Fm.all (p ⟶ q) ⋏ Fm.all (p ⟶ r)) :=
  .iffI (.impI (.andI (.allImpI Prf.hyp0.allImpOpen.andE₁) (.allImpI Prf.hyp0.allImpOpen.andE₂)))
    (.impI (.allImpI (.andI Prf.hyp0.andE₁.allImpOpen Prf.hyp0.andE₂.allImpOpen)))

theorem fraction_column (f g : ZB) (a b : ZT n) (π : QT n) (D H N x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat D)) :
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit f g a b π (H*D) N x))
      (le one (integralBit f g H N x) ⋏
        dividesColumn (quotientRow f) (quotientRow g) a b π D N (pairT H x)) := by
  have i := (ZB.testDiv_join f g N N x x H hh).iffTrans (ZB.both_iff _ _ _ _ _ _)
  have q := (column_test (quotientRow f) (quotientRow g) a b π D N (pairT H x) hd).iffSymm.iffTrans
    (column_criterion _ _ _ _ _ _ _ _ hd hn)
  refine (column_test f g a b π _ N x (Common.one_le_mul H D hh hd)).iffTrans
    (Prf.iffTrans (.iffAll (.iffImp (.iffRefl _) ?_))
      ((split_all _ _ _).iffTrans (.iffAnd i.iffSymm q)))
  have pd := Order.shift_one_le hd
  have ph := Order.shift_one_le hh
  rw [shift_pairT, show Syn.shift (H*D) = Syn.shift H * Syn.shift D from PTm.subst_mul _ _ _]
  exact (fraction_criterion _ _ _ _ _ _ pd ph (shift_norm hn)).iffTrans
    (.iffAnd (.iffRefl _) (test_congr _ _ _ _ _ _ pd (quotient_entry f g _ _ _)).iffSymm)

#print axioms subst_principalBit
#print axioms shift_norm
#print axioms shifted_bit
#print axioms quotient_entry
#print axioms test_congr
#print axioms split_all
#print axioms fraction_column

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
