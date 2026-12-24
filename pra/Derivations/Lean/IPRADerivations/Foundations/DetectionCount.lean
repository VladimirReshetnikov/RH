import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Foundations.ExponentOrder
import IPRADerivations.Foundations.PowerTactics

/-! # Counting two families of indices

A disjoint union of at most M indices and a list of factors of a
bounded integer fits in M⁴ slots. A product of two ranges of size at
most y with an inclusive range up to y⁶ fits in y²⁰ slots. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Foundations.DetectionCount

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c H B M N p v y : PTm n}

/-- Each factor at least two consumes at least one bit of the product bound. -/
theorem count_of_prod_dvd (f : PTm 2) (x : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c) ⟶
      le two (inst2 f (var 0) (Syn.shift x))))
    (hd : Γ ⊢[PRAAx] dvd (ap2 (prodF f) c x) H)
    (hH : Γ ⊢[PRAAx] le one H) (cap : Γ ⊢[PRAAx] le H (pw two B)) :
    Γ ⊢[PRAAx] le c B := by
  refine ExponentOrder.exponent_le_of_unit_le
    (le_trans ?_ (le_trans (dvd_le_of_pos hd (Common.pos_of_one_le hH)) cap))
  exact prod_le_bounded (var 1) f two x c (by simpa [inst2,Syn.shift] using hf)

def indexBits (M : PTm n) := pw M (num 3) + num 5 * pw M two + M

ipra_subst indexBits [pw,subst_ap2]

theorem quartic (hM : Γ ⊢[PRAAx] lt two M) :
    Γ ⊢[PRAAx] le (M + indexBits M) (pw M (num 4)) := by
  unfold indexBits
  ipra_rw* [pw_succ M (num 3),pw_succ M two,Common.pw_two M] using [pw,subst_ap2]
  ipra_le 𝔞 (M*M*M + two*M*M + M)*sl hM + 𝔞 M

theorem small_count (hN : Γ ⊢[PRAAx] le N y) (hp : Γ ⊢[PRAAx] le p (pw y two))
    (hM : Γ ⊢[PRAAx] lt two (N * pw p two))
    (ha : Γ ⊢[PRAAx] le a (N * pw p two))
    (hc : Γ ⊢[PRAAx] le c (indexBits (N * pw p two))) :
    Γ ⊢[PRAAx] le (a+c) (pw y (num 20)) := by
  have size : Γ ⊢[PRAAx] le (N * pw p two) (pw y (num 5)) := by
    refine le_congr (.eqRefl _) ?_ (Common.mul_le_mul hN (pw_le_pw two hp))
    ipra_pow_eq
  refine le_trans (Common.add_le_add ha hc)
    (le_trans (quartic hM) (le_congr (.eqRefl _) ?_ (pw_le_pw (num 4) size)))
  ipra_pow_eq

theorem large_count (hy : Γ ⊢[PRAAx] le two y)
    (ha : Γ ⊢[PRAAx] le a y) (hb : Γ ⊢[PRAAx] le b y)
    (hv : Γ ⊢[PRAAx] le v (pw y (num 6))) :
    Γ ⊢[PRAAx] le (a * (b * succ v)) (pw y (num 20)) := by
  have room : Γ ⊢[PRAAx] lt (pw y (num 6)) (pw y (num 18)) :=
    pw_lt_pw_exp hy (by ipra_le 11)
  have height := le_trans (Order.succ_le_succ hv) room
  refine le_congr (.eqRefl _) ?_ (Common.mul_le_mul ha (Common.mul_le_mul hb height))
  ipra_pow_eq

#print axioms count_of_prod_dvd
#print axioms subst_indexBits
#print axioms quartic
#print axioms small_count
#print axioms large_count

end LeanProofs.IPRA.Foundations.DetectionCount
