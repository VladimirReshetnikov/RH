import IPRADerivations.DiophantineNumberTheory.QuadraticTracePairing
import IPRADerivations.Foundations.SignedDotRemainder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootPrecision
import IPRADerivations.Core.IntegerEquality

/-! # Reducing the quadratic trace quotient to a digit dot product

The modulus m may be any positive divisor of the quadratic norm.
In particular when m = 2 the sign is read from two binary vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root correction corrected)
open SignedEuclidean (remainder exact_digit same_residue)
open LeanProofs.IPRA.ZB (symmetric dot digitDot dot_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def carry (b u v : ZB) (N P r t m x y : PTm n) :=
  ZT.ofNat (quo r m) * dot u v N x y + correction (P*m) t r * dot b v N x y

def readDigit (R a b : ZB) (N p P t m x y : PTm n) :=
  quo (remainder (numerator R a b N p t x y) (P*P*m)) (P*P)

theorem factor (b u z v : ZB) (N P t k m x y : PTm n)
    (h : Γ ⊢[PRAAx] dvd P (pw t k)) (hm : Γ ⊢[PRAAx] dvd m t) :
    let r := root t k
    Γ ⊢[PRAAx] ZT.eq (expanded b u z v N P r t x y)
      (ZT.ofNat (P*P) * (dot z u N x y + ZT.ofNat m * carry b u v N P r t m x y)) := by
  have e := corrected t k P m h hm
  ipra_lc [expanded,carry] 𝔞 (P*P) * ZT.toZ Γ (dot u v N x y) * natEq e.andE₁ +
    𝔞 P * ZT.toZ Γ (dot b v N x y) * ZT.toZ_eq e.andE₂

theorem digit (R a b u z v : ZB) (N p P t k m x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (pos : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] dvd P (pw t k)) (hm : Γ ⊢[PRAAx] dvd m t)
    (hs : Γ ⊢[PRAAx] symmetric R N p)
    (hx : Γ ⊢[PRAAx] split a b u N P (root t k) x)
    (hy : Γ ⊢[PRAAx] split a b u N P (root t k) y)
    (hz : Γ ⊢[PRAAx] dual R a z N p P x)
    (hv : Γ ⊢[PRAAx] dual R b v N p P y) :
    Γ ⊢[PRAAx] readDigit R a b N p P t m x y ≐ rem (digitDot z u N x y m) m := by
  have e := ZT.eq_trans (expansion R a b u z v N p P _ t x y hs hx hy hz hv)
    (factor b u z v N P t k m x y h hm)
  refine (exact_digit (P*P) m _ _ (Common.one_le_mul P P hp hp) pos e).eqTrans ?_
  refine Prf.eqTrans ?_ (dot_remainder z u N x y m pos)
  apply same_residue m _ _ (carry b u v N P (root t k) t m x y) pos
  ipra_lc

#print axioms factor
#print axioms digit

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
