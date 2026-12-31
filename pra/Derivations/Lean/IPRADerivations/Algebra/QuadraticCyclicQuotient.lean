import IPRADerivations.Algebra.QuadraticPrincipalRows
import IPRADerivations.Algebra.QuadraticPrimitive

/-! # One residue for a cyclic quadratic quotient

If π = c + dω and d is a unit modulo the norm M, the residue of
c v − d u modulo M tests divisibility of u + vω by π. The same
linear form on differences tests equality of classes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)
open QuadraticPrimitive (inverse disc square_inverse)
open LeanProofs.IPRA.Foundations.SignedSumDifference (difference)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder multiple_of_zero zero_of_multiple remainder_congr)
open LeanProofs.IPRA.ZB (testDiv testDiv_iff_all)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- In π(π̄ y) = M y the second coordinate determines the first
coordinate of π̄ y modulo M whenever the coefficient of ω is a unit. -/
theorem real_of_imag (a b : ZT n) (π y : QT n) (M : PTm n) (u q : ZT n)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hd : Γ ⊢[PRAAx] inverse π.im M u q)
    (hi : Γ ⊢[PRAAx] remainder (QT.mul a b (QT.conj b π) y).im M ≐ zero) :
    Γ ⊢[PRAAx] remainder (QT.mul a b (QT.conj b π) y).re M ≐ zero := by
  let w := QT.mul a b (QT.conj b π) y
  let t := y.im - (π.re + b * π.im) *
    DiophantineNumberTheory.SignedEuclidean.quotient w.im M
  have h : Γ ⊢[PRAAx] ZT.eq (π.im * w.re) (ZT.ofNat M * t) := by
    have e := multiple_of_zero hm hi
    ipra_zlc [w,t,QT.mul,QT.conj,norm] ZT.toZ Γ y.im * hn -
      ZT.toZ Γ (π.re + b * π.im) * e
  refine zero_of_multiple (u*t - q*w.re) hm ?_
  unfold inverse at hd
  ipra_zlc [w] ZT.toZ Γ u * h - ZT.toZ Γ w.re * hd

private theorem single_at (f g : ZB) (a b : ZT n) (π : QT n) (M x j : PTm n) (u q : ZT n)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hd : Γ ⊢[PRAAx] inverse π.im M u q) :
    Γ ⊢[PRAAx] Fm.iff (remainder ((form f g).val j (imagArgs π x)) M ≐ zero)
      (test a b π (entry f g j x) M) := by
  have e := (coordinates (Γ := Γ) f g a b π j x).andE₂
  refine (Prf.eqIff (remainder_congr hm e) (.eqRefl zero)).iffTrans (.iffI ?_ (.impI Prf.hyp0.andE₂))
  ipra_enter [hi] with [hm,hn,hd]
  exact .andI (real_of_imag _ _ _ _ _ u q hm hn hd hi) hi

theorem single_iff (f g : ZB) (a b : ZT n) (π : QT n) (M N x : PTm n) (u q : ZT n)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hd : Γ ⊢[PRAAx] inverse π.im M u q) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (form f g) N (imagArgs π x) M))
      (le one (testDiv (row f g) (N+N) (rowArgs a b π N x) M)) := by
  refine (testDiv_iff_all (form f g) N (imagArgs π x) M).iffTrans
    (Prf.iffTrans (.iffAll (.iffImp (.iffRefl _) ?_)) (column_test f g a b π M N x hm).iffSymm)
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift M) := by
    simpa [Fm.shift,Syn.shift] using hm.shift
  have norm' : Γ.map Fm.shift ⊢[PRAAx]
      ZT.eq (norm (liftZ a) (liftZ b) (liftQ π)) (ZT.ofNat (Syn.shift M)) := by
    simpa [Fm.shift,Syn.shift,liftQ,liftZ,norm] using hn.shift
  have inv : Γ.map Fm.shift ⊢[PRAAx]
      inverse (liftQ π).im (Syn.shift M) (liftZ u) (liftZ q) := by
    simpa [Fm.shift,Syn.shift,liftQ,liftZ,inverse] using hd.shift
  have e := single_at f g _ _ _ _ (Syn.shift x) (var 0) _ _ pos norm' inv
  simpa only [imagArgs,Syn.shift,subst_args,liftQ,liftZ,ZT.subst_neg] using e

theorem single_square_iff (f g : ZB) (a b : ZT n) (π : QT n) (M N x : PTm n) (A B e h : ZT n)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hb : Γ ⊢[PRAAx] ZT.eq (A*π.re+B*π.im) (ZT.ofNat one))
    (hd : Γ ⊢[PRAAx] inverse (disc a b) M e h) :
    let d := QT.mul a b π π
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (form f g) N (imagArgs d x) (M*M)))
      (dividesColumn f g a b d (M*M) N x) :=
  (single_iff f g a b _ _ N x _ _ (Common.one_le_mul _ _ hm hm)
    (norm_square a b π M hn) (square_inverse _ _ _ _ _ _ _ _ hn hb hd)).iffTrans
      (square_column_criterion f g a b π M N x hm hn)

theorem single_square_difference (f g r s : ZB) (a b : ZT n) (π : QT n) (M N x y : PTm n)
    (A B e h : ZT n) (hm : Γ ⊢[PRAAx] le one M)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hb : Γ ⊢[PRAAx] ZT.eq (A*π.re+B*π.im) (ZT.ofNat one))
    (hd : Γ ⊢[PRAAx] inverse (disc a b) M e h) :
    let d := QT.mul a b π π
    let R := form (difference f r) (difference g s)
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv R N (imagArgs d (pairT x y)) (M*M)))
      (sameColumn f g r s a b d (M*M) N x y) :=
  (single_iff _ _ a b _ _ N (pairT x y) _ _ (Common.one_le_mul _ _ hm hm)
    (norm_square a b π M hn) (square_inverse _ _ _ _ _ _ _ _ hn hb hd)).iffTrans
      (difference_criterion f g r s a b _ _ N x y (Common.one_le_mul _ _ hm hm))

#print axioms real_of_imag
#print axioms single_iff
#print axioms single_square_iff
#print axioms single_square_difference

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
