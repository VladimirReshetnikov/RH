import IPRADerivations.Algebra.QuadraticPullbackMod
import IPRADerivations.DiophantineNumberTheory.QuadraticHermitianDigit
import IPRADerivations.DiophantineNumberTheory.QuadraticHermitianProduct

/-! # Reading a trace digit after a common change of frame

Suppose U* G U agrees with C² R modulo m(Cq)². Pair the columns
after applying U, with denominator Cq. The trace digit equals
the one computed from the original columns over q. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra
open LeanProofs.IPRA.QBody
  (column conjugateTranspose integerMatrix conjArgs mulArgs twoSided scaledCongr pullback
   pullbackArgs pullback_mod congr_trans congr_scale congr_of_eq qt_symm)
open SignedEuclidean (remainder remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramTest (U G : QBody) (R : ZB) (M N T C K u g p : PTm n) :=
  scaledCongr (pullback U G) (integerMatrix R) (ZT.ofNat (C*C)) K N
    (pullbackArgs (-ZT.ofNat T) (ZT.ofNat one) M u g) p

def movedPair (U G : QBody) (f g : ZB) (M N T u p x y : PTm n) :=
  let A := U.mul (column f g)
  let args := mulArgs (-ZT.ofNat T) (ZT.ofNat one) N u
  twoSided (conjugateTranspose A) G A (-ZT.ofNat T) (ZT.ofNat one) M M zero zero
    (conjArgs (ZT.ofNat one) (args x)) p (args y)

theorem moved_pair (U G : QBody) (R f g : ZB) (M N T C K u z p x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] gramTest U G R M N T C K u z p) :
    Γ ⊢[PRAAx] QBody.congr (movedPair U G f g M N T u z x y)
      (Algebra.QuadraticPrincipalIdeal.scale (ZT.ofNat (C*C)) (hermitian R f g N p T x y)) K :=
  congr_trans (pullback_mod U G (integerMatrix R) (column f g) (column f g)
    (-ZT.ofNat T) (ZT.ofNat one) (ZT.ofNat (C*C)) K M N zero zero u z p x y hk h)
    (congr_scale _ hk (congr_of_eq hk (qt_symm (hermitian_product R f g N p T x y zero zero))))

theorem moved_digit (U G : QBody) (R f g : ZB) (M N T d C q m u z p x y : PTm n)
    (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le one C) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (hs : Γ ⊢[PRAAx] ZB.symmetric R N p)
    (h : Γ ⊢[PRAAx] gramTest U G R M N T C ((C*q)*(C*q)*m) u z p) :
    Γ ⊢[PRAAx] hermitianDigit T d (C*q) m (movedPair U G f g M N T u z x y) ≐
      quo (remainder (numerator R f g N p T x y) (q*q*m)) (q*q) := by
  have hC := Common.one_le_mul C q hc hq
  have hk := Common.one_le_mul _ _ (Common.one_le_mul _ _ hC hC) hm
  have r := moved_pair U G R f g _ _ _ _ _ _ _ _ x y hk h
  refine (transport_digit T d C q m _ _ disc hd hc hq hm r).eqTrans
    ((remove_discriminant T d q m _ disc hd hq hm).eqTrans ?_)
  exact congrAp2 quoF (remainder_congr (Common.one_le_mul _ _ (Common.one_le_mul _ _ hq hq) hm)
    (hermitian_coordinates R f g N p T x y hs)) (.eqRefl _)

#print axioms moved_pair
#print axioms moved_digit

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
