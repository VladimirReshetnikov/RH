import IPRADerivations.Algebra.QuadraticFrameCancellation
import IPRADerivations.DiophantineNumberTheory.QuadraticHermitianTrace
import IPRADerivations.DiophantineNumberTheory.SignedScaledDigits

/-! # Precision for digits of a Hermitian pairing

Cancel the discriminant before comparing the two coordinates of
a pairing modulo m times the squared denominator. This avoids a
precision loss at primes dividing the discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open SignedEuclidean (remainder remainder_add remainder_congr scaled_digit squared_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def hermitianDigit (t d q m : PTm n) (z : QT n) :=
  let D := d*(q*q)
  quo (remainder (-(weightedTrace t z)) (D*m)) D

theorem remove_discriminant (t d q m : PTm n) (z : QT n)
    (disc : Γ ⊢[PRAAx] two*two*t ≐ d+one)
    (hd : Γ ⊢[PRAAx] le one d) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] hermitianDigit t d q m z ≐ quo (remainder (z.re+z.im) (q*q*m)) (q*q) := by
  have hq' := Common.one_le_mul q q hq hq
  have hk := Common.one_le_mul _ _ (Common.one_le_mul _ _ hd hq') hm
  refine (scaled_digit d (q*q) m _ _ hd hq' hm (remainder_congr hk ?_)).andE₂
  ipra_zlc -weighted_value t d z disc

theorem coordinate_residue (K : PTm n) (z w : QT n) (e : ZT n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] QBody.congr z (scale e w) K) :
    Γ ⊢[PRAAx] remainder (z.re+z.im) K ≐ remainder (e*(w.re+w.im)) K := by
  refine (remainder_add _ _ _ hk).eqTrans ((rem_of_eq (congrAdd h.andE₁ h.andE₂)).eqTrans
    ((remainder_add _ _ _ hk).eqSymm.eqTrans (remainder_congr hk ?_)))
  ipra_lc [scale]

theorem transport_digit (t d C q m : PTm n) (z w : QT n)
    (disc : Γ ⊢[PRAAx] two*two*t ≐ d+one) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le one C) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] QBody.congr z (scale (ZT.ofNat (C*C)) w) ((C*q)*(C*q)*m)) :
    Γ ⊢[PRAAx] hermitianDigit t d (C*q) m z ≐ hermitianDigit t d q m w := by
  have p := Common.one_le_mul C q hc hq
  have hk := Common.one_le_mul _ _ (Common.one_le_mul _ _ p p) hm
  have e := squared_digit C q m _ _ hc hq hm (coordinate_residue _ _ _ _ hk h)
  exact (remove_discriminant t d _ m z disc hd p hm).eqTrans
    (e.andE₂.eqTrans (remove_discriminant t d q m w disc hd hq hm).eqSymm)

#print axioms remove_discriminant
#print axioms coordinate_residue
#print axioms transport_digit

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
