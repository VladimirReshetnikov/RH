import IPRADerivations.DiophantineNumberTheory.QuadraticTransportDigit
import IPRADerivations.DiophantineNumberTheory.SignedMultiples

/-! # Exact division after a change of frame

The residue below the transported digit is the original residue
multiplied by the discriminant and the square of the clearing factor.
In particular a multiple of q² gives an exact division by d(Cq)². -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra
open SignedEuclidean (remainder remainder_congr scaled_remainder squared_digit zero_of_multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem moved_residue (U G : QBody) (R f g : ZB) (M N T d C q m u z p x y : PTm n)
    (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le one C) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (hs : Γ ⊢[PRAAx] ZB.symmetric R N p)
    (h : Γ ⊢[PRAAx] gramTest U G R M N T C ((C*q)*(C*q)*m) u z p) :
    Γ ⊢[PRAAx] remainder (-(weightedTrace T (movedPair U G f g M N T u z x y))) (d*((C*q)*(C*q))) ≐
      d*(C*C*remainder (numerator R f g N p T x y) (q*q)) := by
  let w := movedPair U G f g M N T u z x y
  have hC := Common.one_le_mul C q hc hq
  have hD := Common.one_le_mul _ _ hC hC
  have hk := Common.one_le_mul _ _ hD hm
  have r := moved_pair U G R f g M N T C _ u z p x y hk h
  have e := squared_digit C q m _ _ hc hq hm (coordinate_residue _ _ _ _ hk r)
  have t := remainder_congr (Common.one_le_mul q q hq hq) (hermitian_coordinates R f g N p T x y hs)
  refine (scaled_remainder d _ _ (w.re+w.im) hd hD ?_).eqTrans
    (congrMul (.eqRefl d) (e.andE₁.eqTrans (congrMul (.eqRefl _) t)))
  ipra_zlc -weighted_value T d w disc

theorem moved_exact (U G : QBody) (R f g : ZB) (M N T d C q m u z p x y : PTm n) (v : ZT n)
    (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le one C) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (hs : Γ ⊢[PRAAx] ZB.symmetric R N p)
    (h : Γ ⊢[PRAAx] gramTest U G R M N T C ((C*q)*(C*q)*m) u z p)
    (e : Γ ⊢[PRAAx] ZT.eq (numerator R f g N p T x y) (ZT.ofNat (q*q) * v)) :
    Γ ⊢[PRAAx] remainder (-(weightedTrace T (movedPair U G f g M N T u z x y))) (d*((C*q)*(C*q))) ≐
      zero := by
  have r := zero_of_multiple v (Common.one_le_mul q q hq hq) e
  exact (moved_residue U G R f g M N T d C q m u z p x y disc hd hc hq hm hs h).eqTrans
    ((congrMul (.eqRefl d) ((congrMul (.eqRefl (C*C)) r).eqTrans (mul_zero _))).eqTrans (mul_zero _))

#print axioms moved_residue
#print axioms moved_exact

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
