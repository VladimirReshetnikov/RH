import ConciseIPRA.Interpretation
import IPRADerivations.Algebra.NormPositive
import IPRADerivations.Core.IntegerEquality
import IPRADerivations.DiophantineNumberTheory.SignedMultiples
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Principal divisibility in a quadratic order

For ω² = a + bω and N(π) = M > 0, membership of y in (π) is decided
by reducing both coordinates of π̄ y modulo M. The two signed quotients
give a witness. The same construction tests membership in (π²). -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)
open LeanProofs.IPRA.DiophantineNumberTheory
open SignedEuclidean (remainder zero_of_multiple multiple_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (a b : ZT n) (π y : QT n) (M : PTm n) : Fm PTm n :=
  let w := QT.mul a b (QT.conj b π) y
  (remainder w.re M ≐ zero) ⋏ (remainder w.im M ≐ zero)

def quotient (a b : ZT n) (π y : QT n) (M : PTm n) : QT n :=
  let w := QT.mul a b (QT.conj b π) y
  ⟨SignedEuclidean.quotient w.re M, SignedEuclidean.quotient w.im M⟩

theorem test_of_mul (a b : ZT n) (π y z : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (h : Γ ⊢[PRAAx] QT.eqFm y (QT.mul a b π z)) :
    Γ ⊢[PRAAx] test a b π y M := by
  refine .andI (zero_of_multiple z.re hM ?_) (zero_of_multiple z.im hM ?_)
  · ipra_zlc [norm,QT.mul,QT.conj] ZT.toZ Γ (QT.conj b π).re * h.andE₁ -
      ZT.toZ Γ (a * π.im) * h.andE₂ + ZT.toZ Γ z.re * hπ
  · ipra_zlc [norm,QT.mul,QT.conj] ZT.toZ Γ π.re * h.andE₂ -
      ZT.toZ Γ π.im * h.andE₁ + ZT.toZ Γ z.im * hπ

private theorem cancel_conjugate (a b : ZT n) (π y z : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hr : Γ ⊢[PRAAx] ZT.eq (QT.mul a b (QT.conj b π) y).re (ZT.ofNat M * z.re))
    (hi : Γ ⊢[PRAAx] ZT.eq (QT.mul a b (QT.conj b π) y).im (ZT.ofNat M * z.im)) :
    Γ ⊢[PRAAx] QT.eqFm y (QT.mul a b π z) := by
  have pos := Common.pos_of_one_le hM
  refine .andI (ZT.cancel_pos pos ?_) (ZT.cancel_pos pos ?_)
  · ipra_zlc [norm,QT.mul,QT.conj] ZT.toZ Γ π.re * hr +
      ZT.toZ Γ (a * π.im) * hi - ZT.toZ Γ y.re * hπ
  · ipra_zlc [norm,QT.mul,QT.conj] ZT.toZ Γ π.im * hr +
      ZT.toZ Γ (QT.conj b π).re * hi - ZT.toZ Γ y.im * hπ

theorem mul_of_test (a b : ZT n) (π y : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (h : Γ ⊢[PRAAx] test a b π y M) :
    Γ ⊢[PRAAx] QT.eqFm y (QT.mul a b π (quotient a b π y M)) :=
  cancel_conjugate a b π y (quotient a b π y M) M hM hπ
    (multiple_of_zero hM h.andE₁) (multiple_of_zero hM h.andE₂)

theorem criterion (a b : ZT n) (π y : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M)) :
    Γ ⊢[PRAAx] Fm.iff (test a b π y M)
      (QT.eqFm y (QT.mul a b π (quotient a b π y M))) :=
  .andI (.impI (mul_of_test a b π y M hM.wk hπ.wk Prf.hyp0))
    (.impI (test_of_mul a b π y (quotient a b π y M) M hM.wk hπ.wk Prf.hyp0))

/-- Equal pairs of remainders characterize equality in the quotient by (π). -/
def sameResidue (a b : ZT n) (π u v : QT n) (M : PTm n) :=
  let U := QT.mul a b (QT.conj b π) u
  let V := QT.mul a b (QT.conj b π) v
  (remainder U.re M ≐ remainder V.re M) ⋏ (remainder U.im M ≐ remainder V.im M)

theorem difference_test (a b : ZT n) (π z u v : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (h : Γ ⊢[PRAAx] QT.eqFm z (QT.sub u v)) :
    Γ ⊢[PRAAx] Fm.iff (test a b π z M) (sameResidue a b π u v M) := by
  unfold sameResidue test
  refine .iffAnd (SignedEuclidean.zero_iff_same_remainder hM ?_)
    (SignedEuclidean.zero_iff_same_remainder hM ?_)
  · ipra_zlc [QT.mul,QT.sub] ZT.toZ Γ (QT.conj b π).re * h.andE₁ +
      ZT.toZ Γ (a * (QT.conj b π).im) * h.andE₂
  · ipra_zlc [QT.mul,QT.sub,QT.conj] ZT.toZ Γ π.re * h.andE₂ - ZT.toZ Γ π.im * h.andE₁

theorem residue_translate (a b : ZT n) (π u v w : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (h : Γ ⊢[PRAAx] QT.eqFm u (QT.add v (QT.mul a b π w))) :
    Γ ⊢[PRAAx] sameResidue a b π u v M := by
  refine (difference_test a b π (QT.sub u v) u v M hM
    (.andI (ZT.eq_refl _) (ZT.eq_refl _))).iffMp (test_of_mul a b π _ w M hM hπ (.andI ?_ ?_))
  · ipra_zlc [QT.sub,QT.add] h.andE₁
  · ipra_zlc [QT.sub,QT.add] h.andE₂

theorem test_translate_iff (a b : ZT n) (π u v w : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (h : Γ ⊢[PRAAx] QT.eqFm u (QT.add v (QT.mul a b π w))) :
    Γ ⊢[PRAAx] Fm.iff (test a b π u M) (test a b π v M) := by
  have e := residue_translate a b π u v w M hM hπ h
  exact .iffAnd (.eqIff e.andE₁ (.eqRefl _)) (.eqIff e.andE₂ (.eqRefl _))

#print axioms difference_test
#print axioms residue_translate
#print axioms test_translate_iff

theorem norm_square (a b : ZT n) (π : QT n) (M : PTm n)
    (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M)) :
    Γ ⊢[PRAAx] ZT.eq (norm a b (QT.mul a b π π)) (ZT.ofNat (M*M)) := by
  ipra_zlc NormPositive.norm_mul (Γ := Γ) a b π π + (ZT.toZ Γ (norm a b π) + 𝔞 M) * hπ

theorem test_of_square_mul (a b : ZT n) (π y z : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (h : Γ ⊢[PRAAx] QT.eqFm y (QT.mul a b (QT.mul a b π π) z)) :
    Γ ⊢[PRAAx] test a b (QT.mul a b π π) y (M*M) :=
  test_of_mul a b _ y z _ (Common.one_le_mul M M hM hM) (norm_square a b π M hπ) h

theorem square_criterion (a b : ZT n) (π y : QT n) (M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M)) :
    let d := QT.mul a b π π
    Γ ⊢[PRAAx] Fm.iff (test a b d y (M*M))
      (QT.eqFm y (QT.mul a b d (quotient a b d y (M*M)))) :=
  criterion a b _ y _ (Common.one_le_mul M M hM hM) (norm_square a b π M hπ)

theorem criterion_closed :
    let a : ZT 13 := ⟨var 0, var 1⟩
    let b : ZT 13 := ⟨var 2, var 3⟩
    let π : QT 13 := ⟨⟨var 4, var 5⟩, ⟨var 6, var 7⟩⟩
    let y : QT 13 := ⟨⟨var 8, var 9⟩, ⟨var 10, var 11⟩⟩
    let M : PTm 13 := succ (var 12)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 13
      (ZT.eq (norm a b π) (ZT.ofNat M) ⟶
        Fm.iff (test a b π y M) (QT.eqFm y (QT.mul a b π (quotient a b π y M)))) :=
  closeUniv 13 (.impI (criterion _ _ _ _ _ (Common.one_le_succ _) Prf.hyp0))

#print axioms test_of_mul
#print axioms mul_of_test
#print axioms criterion
#print axioms norm_square
#print axioms test_of_square_mul
#print axioms square_criterion
#print axioms criterion_closed

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
