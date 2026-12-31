import IPRADerivations.Core.Pairing
import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.Algebra.TraceForm
import IPRADerivations.Core.SignedLinearCombination

/-! # A unit coordinate for the square of a primitive generator

Write π = c + dω, with norm M. Bézout coefficients for c and d
give an inverse of d modulo M. If the discriminant is a unit as
well, the trace identity makes d(2c + bd) a unit modulo M.
One correction lifts its inverse to M². -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.QuadraticPrimitive

open_ipra
open HermitianForms (norm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev disc (a b : ZT n) := TraceForm.disc a b

def inverse (x : ZT n) (M : PTm n) (u q : ZT n) : Fm PTm n :=
  ZT.eq (x*u) (ZT.ofNat one + ZT.ofNat M*q)

def imagInv (a b : ZT n) (π : QT n) (A B : ZT n) :=
  (ZT.natLit 2*A*B - b*A*A)*π.re + (B*B + a*A*A)*π.im

theorem imag_inverse (a b : ZT n) (π : QT n) (M : PTm n) (A B : ZT n)
    (hN : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hBez : Γ ⊢[PRAAx] ZT.eq (A*π.re + B*π.im) (ZT.ofNat one)) :
    Γ ⊢[PRAAx] inverse π.im M (imagInv a b π A B) (-(A*A)) := by
  unfold inverse
  ipra_zlc [norm,imagInv] (ZT.toZ Γ (A*π.re + B*π.im) + 1) * hBez - ZT.toZ Γ (A*A) * hN

def trace (b : ZT n) (π : QT n) := ZT.natLit 2 * π.re + b * π.im

theorem trace_square (a b : ZT n) (π : QT n) (M : PTm n)
    (hN : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M)) :
    Γ ⊢[PRAAx] ZT.eq (trace b π * trace b π)
      (ZT.natLit 4 * ZT.ofNat M + disc a b * π.im * π.im) := by
  ipra_zlc [trace,disc,TraceForm.disc,norm] 4 * hN

private def seed (t e k : ZT n) := t*e*k*k*k

private def carry (d e h k v : ZT n) :=
  let r := d*k
  ZT.natLit 4*d*e*k*k*k + h*r*r*r + v*(r*r+r+ZT.ofNat one)

/-- With r = dk, the product with the proposed inverse is
4Mdek³ + (1 + Mh)r³. Factor r³ − 1 using r − 1 = Mv. -/
private theorem seed_inverse (M : PTm n) (x d t D e h k v : ZT n)
    (hx : Γ ⊢[PRAAx] ZT.eq x (d*t))
    (ht : Γ ⊢[PRAAx] ZT.eq (t*t) (ZT.natLit 4 * ZT.ofNat M + D*d*d))
    (hd : Γ ⊢[PRAAx] inverse d M k v) (hD : Γ ⊢[PRAAx] inverse D M e h) :
    Γ ⊢[PRAAx] inverse x M (seed t e k) (carry d e h k v) := by
  unfold inverse at hd hD ⊢
  ipra_zlc [seed,carry] ZT.toZ Γ (seed t e k) * hx + ZT.toZ Γ (d*e*k*k*k) * ht +
    ZT.toZ Γ (d*k*d*k*d*k) * hD + ZT.toZ Γ (d*k*d*k+d*k+ZT.ofNat one) * hd

theorem lift_inverse (x : ZT n) (M : PTm n) (u q : ZT n)
    (h : Γ ⊢[PRAAx] inverse x M u q) :
    Γ ⊢[PRAAx] inverse x (M*M) (u * (ZT.ofNat one - ZT.ofNat M*q)) (-(q*q)) := by
  unfold inverse at h ⊢
  ipra_zlc (1 - 𝔞 M * ZT.toZ Γ q) * h

private def squareCarry (a b : ZT n) (π : QT n) (A B e h : ZT n) :=
  carry π.im e h (imagInv a b π A B) (-(A*A))

def squareInv (a b : ZT n) (π : QT n) (M : PTm n) (A B e h : ZT n) :=
  seed (trace b π) e (imagInv a b π A B) *
    (ZT.ofNat one - ZT.ofNat M * squareCarry a b π A B e h)

def squareError (a b : ZT n) (π : QT n) (A B e h : ZT n) :=
  let q := squareCarry a b π A B e h
  (-(q*q))

theorem square_inverse (a b : ZT n) (π : QT n) (M : PTm n) (A B e h : ZT n)
    (hN : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hBez : Γ ⊢[PRAAx] ZT.eq (A*π.re + B*π.im) (ZT.ofNat one))
    (hdisc : Γ ⊢[PRAAx] inverse (disc a b) M e h) :
    Γ ⊢[PRAAx] inverse (QT.mul a b π π).im (M*M)
      (squareInv a b π M A B e h) (squareError a b π A B e h) := by
  have hx : Γ ⊢[PRAAx] ZT.eq (QT.mul a b π π).im (π.im * trace b π) := by
    ipra_lc [QT.mul,trace]
  exact lift_inverse _ M _ _ (seed_inverse M _ _ _ _ e h _ _ hx (trace_square a b π M hN)
    (imag_inverse a b π M A B hN hBez) hdisc)

#print axioms imag_inverse
#print axioms trace_square
#print axioms lift_inverse
#print axioms square_inverse

end LeanProofs.IPRA.Algebra.QuadraticPrimitive
