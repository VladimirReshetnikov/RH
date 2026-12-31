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

private theorem split_all (p q r : Fm PTm (n+1)) :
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
  have pd : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D) := by
    simpa [Fm.shift,Syn.shift] using hd.shift
  have ph : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift H) := by
    simpa [Fm.shift,Syn.shift] using hh.shift
  have norm' : Γ.map Fm.shift ⊢[PRAAx]
      ZT.eq (norm (liftZ a) (liftZ b) (liftQ π)) (ZT.ofNat (Syn.shift D)) := by
    simpa [Fm.shift,Syn.shift,liftQ,liftZ,norm] using hn.shift
  rw [shift_pairT, show Syn.shift (H*D) = Syn.shift H * Syn.shift D from PTm.subst_mul _ _ _]
  exact (fraction_criterion _ _ _ _ _ _ pd ph norm').iffTrans
    (.iffAnd (.iffRefl _) (test_congr _ _ _ _ _ _ pd (quotient_entry f g _ _ _)).iffSymm)

#print axioms quotient_entry
#print axioms test_congr
#print axioms fraction_column

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
