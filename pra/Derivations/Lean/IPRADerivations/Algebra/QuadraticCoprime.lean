import IPRADerivations.Algebra.QuadraticPrimitive
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.SquarefreePair
import IPRADerivations.Core.IntegerEquality
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Foundations.SignedBezout

/-! # Bézout coefficients for primitive quadratic elements

A common divisor of the two coordinates has its square dividing the
norm. If the norm is a product of two distinct primes, the coordinates
therefore generate the unit ideal in the integers. The same coefficient
programs work when either coordinate vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.QuadraticCoprime

open_ipra
open HermitianForms (norm)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime square_divisor_one)
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_ofNat zabs_scale)
open LeanProofs.IPRA.Foundations.SignedBezout
  (sign sign_sq signed_abs u v g combination subst_sign subst_u subst_v)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeffRe (x y : ZT n) : ZT n := sign x * u (zabs x) y
def coeffIm (x y : ZT n) : ZT n := v (zabs x) y

ipra_subst coeffRe [ZT.subst_mul,subst_sign,subst_u,subst_zabs]
ipra_subst coeffIm [subst_v,subst_zabs]

theorem combination_gcd (x y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (coeffRe x y*x + coeffIm x y*y) (ZT.ofNat (gcd (zabs x) (zabs y))) := by
  have a := signed_abs (Γ := Γ) x
  have s := sign_sq (Γ := Γ) x
  have c := combination (Γ := Γ) (zabs x) y
  ipra_zlc [coeffRe,coeffIm,g] c + ZT.toZ Γ (u (zabs x) y * ZT.ofNat (zabs x)) * s -
    ZT.toZ Γ (u (zabs x) y * sign x) * a

private def part (d : PTm n) (x : ZT n) := sign x * ZT.ofNat (quo (zabs x) d)

private theorem factor (d : PTm n) (x : ZT n) (h : Γ ⊢[PRAAx] dvd d (zabs x)) :
    Γ ⊢[PRAAx] ZT.eq x (ZT.ofNat d * part d x) := by
  ipra_lc [part] ZT.toZ Γ (sign x) * natEq (factor_of_dvd h) - ZT.toZ_eq (signed_abs (Γ := Γ) x)

theorem square_dvd_norm (a b : ZT n) (π : QT n) (d M : PTm n)
    (h : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M))
    (hr : Γ ⊢[PRAAx] dvd d (zabs π.re)) (hi : Γ ⊢[PRAAx] dvd d (zabs π.im)) :
    Γ ⊢[PRAAx] dvd (d*d) M := by
  let z : QT n := ⟨part d π.re,part d π.im⟩
  have hx := factor d π.re hr
  have hy := factor d π.im hi
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat M) (ZT.ofNat (d*d) * norm a b z) := by
    ipra_zlc [norm,z] -h + ZT.toZ Γ (π.re + ZT.ofNat d*z.re + b*π.im) * hx +
      ZT.toZ Γ (b*ZT.ofNat d*z.re - a*(π.im + ZT.ofNat d*z.im)) * hy
  exact dvd_of_multiple ((zabs_ofNat M).eqSymm.eqTrans
    ((zabs_congr (ZT.toZ_eq e)).eqTrans (zabs_scale (d*d) (norm a b z))))

theorem bezout (a b : ZT n) (π : QT n) (p q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hlt : Γ ⊢[PRAAx] lt p q)
    (h : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat (p*q))) :
    Γ ⊢[PRAAx] ZT.eq (coeffRe π.re π.im * π.re + coeffIm π.re π.im * π.im) (ZT.ofNat one) := by
  have hd := Gcd.gcd_dvd_all (Γ := Γ) (zabs π.re) (zabs π.im)
  have hs := square_dvd_norm a b π _ _ h hd.andE₁ hd.andE₂
  exact ZT.eq_trans (combination_gcd π.re π.im)
    (ZT.ofNat_congr (square_divisor_one hp hq (Common.ne_of_lt hlt) hs))

/-- The discriminant of an imaginary order is the negative of
the positive parameter used in the coprimality test. -/
theorem inverse_negative (z : ZT n) (d M : PTm n)
    (hz : Γ ⊢[PRAAx] ZT.eq z (-ZT.ofNat d)) (hc : Γ ⊢[PRAAx] gcd d M ≐ one) :
    Γ ⊢[PRAAx] QuadraticPrimitive.inverse z M (-(u d (ZT.ofNat M))) (-(v d (ZT.ofNat M))) := by
  have e := (Gcd.congrGcd (.eqRefl d) (zabs_ofNat (Γ := Γ) M)).eqTrans hc
  have h := combination (Γ := Γ) d (ZT.ofNat M)
  unfold QuadraticPrimitive.inverse
  ipra_lc [g] ZT.toZ_eq h + natEq e - ZT.toZ Γ (u d (ZT.ofNat M)) * ZT.toZ_eq hz

#print axioms inverse_negative

theorem bezout_closed :
    let a : ZT 10 := ⟨var 0,var 1⟩
    let b : ZT 10 := ⟨var 2,var 3⟩
    let π : QT 10 := ⟨⟨var 4,var 5⟩,⟨var 6,var 7⟩⟩
    let p : PTm 10 := var 8
    let q : PTm 10 := var 9
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
      (prime p ⋏ prime q ⋏ lt p q ⋏ ZT.eq (norm a b π) (ZT.ofNat (p*q)) ⟶
        ZT.eq (coeffRe π.re π.im * π.re + coeffIm π.re π.im * π.im) (ZT.ofNat one)) :=
  closeUniv 10 (.impI (bezout _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

#print axioms subst_coeffRe
#print axioms subst_coeffIm
#print axioms combination_gcd
#print axioms square_dvd_norm
#print axioms bezout
#print axioms bezout_closed

end LeanProofs.IPRA.Algebra.QuadraticCoprime
