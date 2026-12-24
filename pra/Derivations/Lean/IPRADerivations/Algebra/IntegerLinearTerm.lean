import IPRADerivations.Core.IntCancel
import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.LinearCombination

/-! # Reading a linear coefficient from one integer evaluation

Suppose two expressions have the same value at m and each comes with
an explicit integral remainder after its linear term. If m exceeds the
absolute difference of the two coefficients, the coefficients agree.
Taking m one larger than that difference always suffices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.IntegerLinearTerm

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance (le_absd_l le_absd_r)
open LeanProofs.IPRA.IntOrder (zabs zabs_scale zabs_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m : PTm n} {a b x y r s : ZT n}

theorem small_multiple (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat m * r))
    (small : Γ ⊢[PRAAx] lt (zabs a) m) : Γ ⊢[PRAAx] ZT.eq a (ZT.natLit 0) := by
  have size := (zabs_congr (ZT.toZ_eq h)).eqTrans (zabs_scale m r)
  have tiny := Order.lt_of_mul_lt_mul_left
    (lt_congr size (Common.mul_one_right _).eqSymm small)
  have zeroR := le_antisymm (Order.le_of_lt_succ tiny) (zero_le _)
  have zeroA := size.eqTrans ((congrMul (.eqRefl m) zeroR).eqTrans (mul_zero m))
  have trim (u : PTm n) := (congrAdd (.eqRefl u) zeroA).eqTrans (add_zero u)
  have e := le_antisymm
    (le_congr (.eqRefl _) (trim _) (le_absd_l a.pos a.neg))
    (le_congr (.eqRefl _) (trim _) (le_absd_r a.pos a.neg))
  exact congrAdd e (.eqRefl zero) |>.eqTrans (add_comm _ _)

/-- The remainder may depend on the evaluation point. -/
def expansion (m : PTm n) (a r : ZT n) :=
  ZT.ofNat m * a + ZT.ofNat (m*m) * r

ipra_subst expansion [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]

theorem unique (small : Γ ⊢[PRAAx] lt (zabs (a-b)) m)
    (h : Γ ⊢[PRAAx] ZT.eq (expansion m a r) (expansion m b s)) :
    Γ ⊢[PRAAx] ZT.eq a b := by
  have pos : Γ ⊢[PRAAx] le one m := le_trans (Order.succ_le_succ (zero_le _)) small
  have diff : Γ ⊢[PRAAx] ZT.eq (a-b) (ZT.ofNat m * (s-r)) := by
    apply zt_mul_eq_cancel_nat_left pos
    unfold expansion at h
    ipra_lc ZT.toZ_eq h
  have z := ZT.toZ_eq (small_multiple diff small)
  simp only [ZT.toZ_sub, ZT.toZ_natLit, Nat.cast_zero] at z
  exact ZT.derive (sub_eq_zero.mp z)

theorem compare (left : Γ ⊢[PRAAx] ZT.eq x (expansion m a r))
    (right : Γ ⊢[PRAAx] ZT.eq y (expansion m b s))
    (same : Γ ⊢[PRAAx] ZT.eq x y) (small : Γ ⊢[PRAAx] lt (zabs (a-b)) m) :
    Γ ⊢[PRAAx] ZT.eq a b :=
  unique small (r := r) (s := s) (ZT.derive
    ((ZT.toZ_eq left).symm.trans ((ZT.toZ_eq same).trans (ZT.toZ_eq right))))

#print axioms small_multiple
#print axioms subst_expansion
#print axioms unique
#print axioms compare

end LeanProofs.IPRA.Algebra.IntegerLinearTerm
