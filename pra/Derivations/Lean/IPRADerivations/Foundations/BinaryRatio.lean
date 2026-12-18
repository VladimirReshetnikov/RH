import IPRADerivations.Algebra.FTABounds
import IPRADerivations.Foundations.StrictBinaryLength
import IPRADerivations.Core.Division

/-! # Least dyadic majorant of a positive integer ratio

Divide the numerator minus one, then add one before taking the least
binary exponent. For the ratio (2T / (2T−1))^e, Bernoulli's inequality
gives a coarse bound of one digit for every T factors. The actual
exponent is computed exactly and can be smaller. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Foundations.BinaryRatio

open_ipra
open LeanProofs.IPRA.Algebra.FTABounds (bernoulli_down)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder (binary_length_le_of_le_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y a b t e k : PTm n}

def digits (x y : PTm n) := binaryLength (succ (quo (pred x) y))

ipra_subst digits [subst_binaryLength,quo,subst_ap2]

theorem covers (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le x (y*pw two (digits x y)) := by
  have h := Division.lt_mul_succ_quo (x := pred x) (Common.pos_of_one_le hy)
  exact le_trans (le_congr (Common.pos_of_one_le hx).eqSymm (.eqRefl _) h)
    (mul_le_mul_left y (binary_length_correct _).andE₁)

theorem least (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y)
    (h : Γ ⊢[PRAAx] le x (y*pw two k)) :
    Γ ⊢[PRAAx] le (digits x y) k :=
  binary_length_le_of_le_pow _ _ (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hy)
    (le_congr (Common.pos_of_one_le hx) (.eqRefl _) h))

theorem half_block (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le (pw (two*t) t) (pw (pred (two*t)) t*two) := by
  have eq := Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two ht)
  have h := bernoulli_down (Γ := Γ) (pred (two*t)) t
  have h₁ := le_congr (congrMul (congrAp2 powF (.eqRefl _) eq.eqSymm)
    (congrMonus eq.eqSymm (.eqRefl t))) (congrMul eq.eqSymm (.eqRefl _)) h
  have cut : Γ ⊢[PRAAx] monus (two*t) t ≐ t :=
    (congrMonus (show Γ ⊢[PRAAx] two*t ≐ t+t by ipra_ring) (.eqRefl t)).eqTrans (add_monus' _ _)
  apply Common.mul_cancel_le ht
  ipra_le sl h₁ with 𝔞 (pw (two*t) t)*natEq cut

theorem restrict_exponent {r : PTm n} (ha : Γ ⊢[PRAAx] le one a)
    (small : Γ ⊢[PRAAx] le b a) (part : Γ ⊢[PRAAx] le e k)
    (h : Γ ⊢[PRAAx] le (pw a k) (pw b k * r)) :
    Γ ⊢[PRAAx] le (pw a e) (pw b e * r) := by
  let d := monus k e
  have expand (c : PTm n) : Γ ⊢[PRAAx] pw c k ≐ pw c e * pw c d :=
    (congrAp2 powF (eq_add_of_le part) (.eqRefl _)).eqTrans (pw_add _ _ _)
  have z := le_congr (expand a) (congrMul (expand b) (.eqRefl _)) h
  apply Common.mul_cancel_le (pw_one_le ha d)
  ipra_le sl z + 𝔞 (pw b e*r)*sl (pw_le_pw d small)

def powerDigits (t e : PTm n) := digits (pw (two*t) e) (pw (pred (two*t)) e)

ipra_subst powerDigits [subst_digits,pw,subst_ap2]

theorem base_pos (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le one (pred (two*t)) :=
  Common.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le
    (show Γ ⊢[PRAAx] le two (two*t) by ipra_le! with [ht])) (by ipra_le! with [ht]))

theorem power_covers (e : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le (pw (two*t) e) (pw (pred (two*t)) e * pw two (powerDigits t e)) :=
  covers (pw_one_le (Common.one_le_mul _ _ Common.one_le_two ht) e)
    (pw_one_le (base_pos ht) e)

theorem power_le (ht : Γ ⊢[PRAAx] le one t) (size : Γ ⊢[PRAAx] le e (t*k)) :
    Γ ⊢[PRAAx] le (powerDigits t e) k := by
  have pos := Common.one_le_mul _ _ Common.one_le_two ht
  have low := base_pos ht
  apply least (pw_one_le pos e) (pw_one_le low e)
  apply restrict_exponent pos (le_of_lt (Common.pred_lt (Common.pos_of_one_le pos))) size
  exact le_congr (pw_pow _ _ _) ((pw_mul_bases _ _ _).eqTrans
    (congrMul (pw_pow _ _ _) (.eqRefl _))) (pw_le_pw k (half_block ht))

theorem power_mono (ht : Γ ⊢[PRAAx] le one t) (h : Γ ⊢[PRAAx] le e k) :
    Γ ⊢[PRAAx] le (powerDigits t e) (powerDigits t k) := by
  have pos := Common.one_le_mul _ _ Common.one_le_two ht
  apply least (pw_one_le pos e) (pw_one_le (base_pos ht) e)
  exact restrict_exponent pos (le_of_lt (Common.pred_lt (Common.pos_of_one_le pos))) h
    (power_covers k ht)

#print axioms power_mono
#print axioms covers
#print axioms least
#print axioms half_block
#print axioms power_covers
#print axioms power_le

end LeanProofs.IPRA.Foundations.BinaryRatio
