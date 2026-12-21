import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.GapDecision

/-! # Nearest multiples of an integer

Any multiple within half a step minimizes the absolute error. If one
candidate lies strictly within half a step then it is the only choice.
Both statements include zero step size, for which the strict premise
is impossible. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NearestMultiple

open_ipra
open GapDecision (zabs zabs_congr zabs_neg zabs_scale zabs_tri)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u a b : ZT n} {D : PTm n}

theorem unique (ha : Γ ⊢[PRAAx] le (two*zabs (u-ZT.ofNat D*a)) D)
    (hb : Γ ⊢[PRAAx] lt (two*zabs (u-ZT.ofNat D*b)) D) :
    Γ ⊢[PRAAx] ZT.eq a b := by
  have ht : Γ ⊢[PRAAx] le (D*zabs (a-b)) (zabs (u-ZT.ofNat D*b)+zabs (u-ZT.ofNat D*a)) := by
    refine le_congr (zabs_scale D (a-b)) (congrAdd (.eqRefl _) (zabs_neg _)) (zabs_tri ?_)
    simp only [ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_neg]
    ring
  have e : Γ ⊢[PRAAx] zabs (a-b) ≐ zero := by
    apply Order.eq_zero_of_lt_one
    apply Order.lt_of_mul_lt_mul_left (c := two*D)
    ipra_le 2*sl ht + sl ha + sl hb
  exact (le_antisymm (a := (a-b).pos) (b := (a-b).neg) (Common.add_eq_zero_left e)
    (Common.add_eq_zero_right e)).eqTrans (add_comm _ _)

theorem best (ha : Γ ⊢[PRAAx] le (two*zabs (u-ZT.ofNat D*a)) D) (b : ZT n) :
    Γ ⊢[PRAAx] le (zabs (u-ZT.ofNat D*a)) (zabs (u-ZT.ofNat D*b)) := by
  ipra_cases (lt_or_le (two*zabs (u-ZT.ofNat D*b)) D) as [near,far] with [ha]
  · apply Order.le_of_eq
    apply zabs_congr
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_eq (unique ha near)]
  · exact Common.mul_cancel_le (c := two) (by ipra_pos) (le_trans ha far)

#print axioms unique
#print axioms best

end LeanProofs.IPRA.Foundations.NearestMultiple
