import IPRADerivations.DiophantineNumberTheory.QuadraticTraceSupport
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceDigitCongruence
import IPRADerivations.DiophantineNumberTheory.SignedMultiples

/-! # Exact division of the quadratic trace numerator

Factoring at the divisor 1 proves divisibility by P². We may then
read the signed quotient at any positive modulus, including 4 when
only 2 divides the quadratic norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_remainder_mul (a : ZT n) (d m : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rem (remainder a (d*m)) m ≐ remainder a m := by
  refine ((same_residue m a (ZT.ofNat (remainder a (d*m)))
    (ZT.ofNat d * quotient a (d*m)) hm ?_).eqTrans (remainder_nat m _ hm)).eqSymm
  ipra_lc ZT.toZ_eq (euclidean a (d*m) (Common.one_le_mul d m hd hm)).andE₁

#print axioms rem_remainder_mul

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open SignedEuclidean (quotient remainder zero_of_multiple multiple_of_zero exact_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem numerator_zero (R a b u z v : ZB) (N p P t k x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw t k))
    (hs : Γ ⊢[PRAAx] ZB.symmetric R N p)
    (hx : Γ ⊢[PRAAx] split a b u N P (root t k) x)
    (hy : Γ ⊢[PRAAx] split a b u N P (root t k) y)
    (hz : Γ ⊢[PRAAx] dual R a z N p P x)
    (hv : Γ ⊢[PRAAx] dual R b v N p P y) :
    Γ ⊢[PRAAx] remainder (numerator R a b N p t x y) (P*P) ≐ zero :=
  zero_of_multiple _ (Common.one_le_mul P P hp hp)
    (ZT.eq_trans (expansion R a b u z v N p P _ t x y hs hx hy hz hv)
      (factor b u z v N P t k one x y h (dvd_of_multiple (one_mul t).eqSymm)))

theorem readDigit_of_exact (R a b : ZB) (N p P t m x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] remainder (numerator R a b N p t x y) (P*P) ≐ zero) :
    Γ ⊢[PRAAx] readDigit R a b N p P t m x y ≐
      remainder (quotient (numerator R a b N p t x y) (P*P)) m :=
  let h := Common.one_le_mul P P hp hp
  exact_digit (P*P) m _ _ h hm (multiple_of_zero h e)

theorem readDigit_reduce (R a b : ZB) (N p P t d m x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] remainder (numerator R a b N p t x y) (P*P) ≐ zero) :
    Γ ⊢[PRAAx] rem (readDigit R a b N p P t (d*m) x y) m ≐ readDigit R a b N p P t m x y :=
  (congrAp2 remF (readDigit_of_exact R a b N p P t _ x y hp (Common.one_le_mul d m hd hm) e)
    (.eqRefl m)).eqTrans ((SignedEuclidean.rem_remainder_mul _ d m hd hm).eqTrans
      (readDigit_of_exact R a b N p P t m x y hp hm e).eqSymm)

#print axioms numerator_zero
#print axioms readDigit_of_exact
#print axioms readDigit_reduce

namespace Columns

theorem numerator_zero_at (R A B : ZB) (N P t k x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw t k))
    (hs : Γ ⊢[PRAAx] ZB.symmetric R N P)
    (hx : Γ ⊢[PRAAx] le one (check R A B N P (root t k) x))
    (hy : Γ ⊢[PRAAx] le one (check R A B N P (root t k) y)) :
    let r := root t k
    Γ ⊢[PRAAx] remainder (numerator R (a A B) (lift B) N P t
      (data N P r x) (data N P r y)) (P*P) ≐ zero :=
  numerator_zero R _ _ _ _ _ N P P t k _ _ hp h hs (split_data _ _ _ _ _ _)
    (split_data _ _ _ _ _ _) (dual_left R A B _ _ _ _ hp hx) (dual_right R A B _ _ _ _ hp hy)

theorem readDigit_exact_at (R A B : ZB) (N P t k m x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] dvd P (pw t k)) (hs : Γ ⊢[PRAAx] ZB.symmetric R N P)
    (hx : Γ ⊢[PRAAx] le one (check R A B N P (root t k) x))
    (hy : Γ ⊢[PRAAx] le one (check R A B N P (root t k) y)) :
    let i := data N P (root t k) x
    let j := data N P (root t k) y
    Γ ⊢[PRAAx] readDigit R (a A B) (lift B) N P P t m i j ≐
      remainder (quotient (numerator R (a A B) (lift B) N P t i j) (P*P)) m :=
  readDigit_of_exact R _ _ N P P t m _ _ hp hm (numerator_zero_at R A B N P t k x y hp h hs hx hy)

/-- Transfer the divisibility test to the two pairs returned by `recover_pair`. -/
theorem numerator_zero_of_recovery (R A B f g : ZB) (N P t k x y i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw t k))
    (hs : Γ ⊢[PRAAx] ZB.symmetric R N P)
    (hx : Γ ⊢[PRAAx] le one (check R A B N P (root t k) x))
    (hy : Γ ⊢[PRAAx] le one (check R A B N P (root t k) y))
    (left : Γ ⊢[PRAAx] ZB.sameOn (a A B) f N (data N P (root t k) x) i ⋏
      ZB.sameOn (lift B) g N (data N P (root t k) x) i)
    (right : Γ ⊢[PRAAx] ZB.sameOn (a A B) f N (data N P (root t k) y) j ⋏
      ZB.sameOn (lift B) g N (data N P (root t k) y) j) :
    Γ ⊢[PRAAx] remainder (numerator R f g N P t i j) (P*P) ≐ zero := by
  have e := numerator_congr R _ _ f g N P t _ _ i j left.andE₁ left.andE₂ right.andE₁ right.andE₂
  exact (SignedEuclidean.remainder_congr (Common.one_le_mul P P hp hp) e).eqSymm.eqTrans
    (numerator_zero_at R A B N P t k x y hp h hs hx hy)

#print axioms numerator_zero_at
#print axioms readDigit_exact_at
#print axioms numerator_zero_of_recovery

end Columns

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
