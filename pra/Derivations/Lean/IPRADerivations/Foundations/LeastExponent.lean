import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.DyadicGain

/-!
# Least powers covering a threshold

For a base b ≥ 2 the least exponent with x ≤ b^j is at most x.
At x = d + 1 this gives the number of base-b digits of d, counting
zero digits for zero. Minimality holds for any base if a cover is given.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.LeastExponent

open_ipra
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb amplitude_reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coverBody : PTm 2 :=
  monus (sndT (var 1)) (pw (fstT (var 1)) (var 0))

/-- Search exponents 0 through x for a power at least x. -/
def leastExponent (b x : PTm n) : PTm n :=
  Search.mu coverBody (succ x) (pairT b x)

ipra_subst leastExponent [Search.mu]

private theorem cover_at (b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 coverBody i (pairT b x) ≐ monus x (pw b i) := by
  ipra_eval [coverBody, pw]

theorem least_exponent_found (b x : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le x (pw b (leastExponent b x)) ⋏ le (leastExponent b x) x := by
  have candidate : Γ ⊢[PRAAx] inst2 coverBody x (pairT b x) ≐ zero :=
    (cover_at b x x).eqTrans (le_trans (amplitude_absorb x) (pw_le_pw x hb))
  have found := Search.search_found (N := succ x) candidate (le_refl (succ x))
  exact .andI ((cover_at b x (leastExponent b x)).eqSymm.eqTrans found.andE₂.andE₁) found.andE₂.andE₂

theorem earlier_power_lt (b x j : PTm n) (hj : Γ ⊢[PRAAx] lt j (leastExponent b x)) :
    Γ ⊢[PRAAx] lt (pw b j) x := by
  have absent := Search.search_minimal (f := coverBody) (N := succ x) (x := pairT b x) hj
  refine .orE (lt_or_le (pw b j) x) Prf.hyp0 ?_
  exact .botE _ (absent.wk.impE ((cover_at b x j).eqTrans Prf.hyp0))

theorem least_exponent_le (b x j : PTm n)
    (cover : Γ ⊢[PRAAx] le x (pw b j)) :
    Γ ⊢[PRAAx] le (leastExponent b x) j := by
  refine .orE (lt_or_le j (leastExponent b x)) ?_ Prf.hyp0
  exact le_lt_absurd _ cover.wk (earlier_power_lt b x j Prf.hyp0)

/-- A strict upper bound on all earlier powers controls the first successful one. -/
theorem least_power_bound (b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hy : Γ ⊢[PRAAx] le one y) (h : Γ ⊢[PRAAx] le x (succ y)) :
    Γ ⊢[PRAAx] le (pw b (leastExponent b x)) (b*y) := by
  let e := leastExponent b x
  ipra_rcases zero_or_succ e as z | pos with [hb,hy,h]
  · exact le_congr ((congrAp2 powF z (.eqRefl b)).eqTrans (pw_zero b)).eqSymm
      (.eqRefl _) (Common.one_le_mul b y hb hy)
  · have previous := earlier_power_lt b x (pred e) (Common.pred_lt pos)
    have cap := Common.le_of_lt_succ (lt_of_lt_of_le previous h)
    have power := (congrAp2 powF pos (.eqRefl b)).eqTrans (pw_succ b (pred e))
    exact le_congr power.eqSymm (mul_comm y b) (mul_le_mul_right b cap)

theorem least_power_upper (b x : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw b (leastExponent b x)) (b*x) :=
  least_power_bound b x x (le_trans Common.one_le_two hb) hx (le_succ_self x)

/-- The least exponent j with d < b^j, including j = 0 for d = 0. -/
def digitCount (b d : PTm n) := leastExponent b (succ d)
ipra_subst digitCount [subst_leastExponent]

theorem digit_count_cover (b d : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] lt d (pw b (digitCount b d)) :=
  (least_exponent_found b (succ d) hb).andE₁

theorem digit_count_le (b d : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le (digitCount b d) d :=
  least_exponent_le b (succ d) d (le_trans (amplitude_reserve d) (pw_le_pw d hb))

theorem power_le_of_lt_digit_count (b d j : PTm n) (h : Γ ⊢[PRAAx] lt j (digitCount b d)) :
    Γ ⊢[PRAAx] le (pw b j) d :=
  Common.le_of_lt_succ (earlier_power_lt b (succ d) j h)

theorem lt_digit_count_of_power_le (b d j : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (h : Γ ⊢[PRAAx] le (pw b j) d) : Γ ⊢[PRAAx] lt j (digitCount b d) := by
  refine .orE (lt_or_le j (digitCount b d)) Prf.hyp0 ?_
  exact le_lt_absurd _ (le_trans (pw_le_pw_exp (le_trans Common.one_le_two hb.wk) Prf.hyp0) h.wk)
    (digit_count_cover b d hb.wk)

theorem digit_count_positive (b d : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (hd : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] le one (digitCount b d) :=
  lt_digit_count_of_power_le b d zero hb (le_congr (pw_zero b).eqSymm (.eqRefl _) hd)

#print axioms least_exponent_found
#print axioms earlier_power_lt
#print axioms least_exponent_le
#print axioms least_power_bound
#print axioms least_power_upper
#print axioms digit_count_cover
#print axioms digit_count_le
#print axioms power_le_of_lt_digit_count
#print axioms lt_digit_count_of_power_le
#print axioms digit_count_positive

end LeanProofs.IPRA.Foundations.LeastExponent
