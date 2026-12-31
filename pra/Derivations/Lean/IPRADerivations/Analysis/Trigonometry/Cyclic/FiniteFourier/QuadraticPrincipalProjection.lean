import IPRADerivations.Algebra.QuadraticCyclicQuotient
import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.SignedRowProjection

/-! # Fourier selection at the square of a principal ideal

For an unramified primitive generator of norm M, the quotient by
its square needs one cyclic coordinate modulo M² per entry. The
normalized mean is within 1/(M^(2N) 2^t) of the zero-class indicator,
or the equality indicator when applied to a difference of lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 28800

namespace LeanProofs.IPRA.Analysis.FiniteFourier

open_ipra
open LeanProofs.IPRA.Algebra
open HermitianForms (norm)
open QuadraticPrimitive (disc inverse)
open QuadraticPrincipalIdeal
  (form imagArgs dividesColumn sameColumn single_square_iff single_square_difference)
open LeanProofs.IPRA.Foundations.SignedSumDifference (difference)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalNaturalScale (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectionLaw (f : ZB) (D N x t : PTm n) (target : Fm PTm n) :=
  let bit := ZB.testDiv f N x D
  Fm.iff (le one bit) target ⋏
    distanceBounded (signedMean f D N x t) (naturalPoint bit) one (pw D N * unit t)

def squareLaw (f g r s : ZB) (a b : ZT n) (π : QT n) (M N x y t : PTm n) :=
  let d := QT.mul a b π π
  let D := M*M
  projectionLaw (form f g) D N (imagArgs d x) t (dividesColumn f g a b d D N x) ⋏
    projectionLaw (form (difference f r) (difference g s)) D N (imagArgs d (pairT x y)) t
      (sameColumn f g r s a b d D N x y)

theorem square_projection (f g r s : ZB) (a b : ZT n) (π : QT n)
    (M N x y t : PTm n) (A B e h : ZT n)
    (hm : Γ ⊢[PRAAx] le one M)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hb : Γ ⊢[PRAAx] ZT.eq (A*π.re+B*π.im) (ZT.ofNat one))
    (hd : Γ ⊢[PRAAx] inverse (disc a b) M e h) :
    Γ ⊢[PRAAx] squareLaw f g r s a b π M N x y t := by
  have hp := Common.one_le_mul M M hm hm
  exact .andI
    (.andI (single_square_iff f g a b π M N x A B e h hm hn hb hd) (signed_mean _ _ _ _ _ hp))
    (.andI (single_square_difference f g r s a b π M N x y A B e h hm hn hb hd)
      (signed_mean _ _ _ _ _ hp))

theorem square_projection_closed (f g r s : ZB) :
    let a : ZT 21 := ⟨var 0,var 1⟩
    let b : ZT 21 := ⟨var 2,var 3⟩
    let π : QT 21 := ⟨⟨var 4,var 5⟩,⟨var 6,var 7⟩⟩
    let M : PTm 21 := succ (var 8)
    let A : ZT 21 := ⟨var 9,var 10⟩
    let B : ZT 21 := ⟨var 11,var 12⟩
    let e : ZT 21 := ⟨var 13,var 14⟩
    let h : ZT 21 := ⟨var 15,var 16⟩
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 21
      (ZT.eq (norm a b π) (ZT.ofNat M) ⋏ ZT.eq (A*π.re+B*π.im) (ZT.ofNat one) ⋏
        inverse (disc a b) M e h ⟶
        squareLaw f g r s a b π M (var 17) (var 18) (var 19) (var 20)) :=
  closeUniv 21 (.impI (square_projection f g r s _ _ _ _ _ _ _ _ _ _ _ _
    (Common.one_le_succ _) Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

#print axioms square_projection
#print axioms square_projection_closed

end LeanProofs.IPRA.Analysis.FiniteFourier
