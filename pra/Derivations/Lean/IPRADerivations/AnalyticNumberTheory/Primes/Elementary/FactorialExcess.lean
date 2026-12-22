import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Clearing a truncated difference at factorial scale

For a positive denominator `q` the difference `(Y/q − W)₊`
can be computed at scale `X!` using the integer quotient `X!/q`
whenever `Y ≤ X W`. This remains exact for `q > X`, since the
positive part then vanishes on both sides. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorialExcess

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Common (monus_scale pos_of_one_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_excess (q Y W F : PTm n) (div : Γ ⊢[PRAAx] q*quo F q ≐ F) :
    Γ ⊢[PRAAx] q*monus (quo F q*Y) (F*W) ≐ F*monus Y (q*W) := by
  refine (monus_scale _ _ q).eqSymm.eqTrans (Prf.eqTrans ?_ (monus_scale Y (q*W) F))
  exact congrMonus (by ipra_lc 𝔞 Y * natEq div) (by ipra_ring)

theorem covered (q Y W F : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le Y (q*W)) :
    Γ ⊢[PRAAx] monus (quo F q*Y) (F*W) ≐ zero := by
  have pay := Division.quo_mul_le (x := F) (pos_of_one_le hq)
  change Γ ⊢[PRAAx] le (quo F q*Y) (F*W)
  ipra_le 𝔞 (quo F q)*sl hw + 𝔞 W*sl pay

theorem factorial_excess (q Y W X : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (cover : Γ ⊢[PRAAx] le Y (X*W)) :
    Γ ⊢[PRAAx] q*monus (quo (fact X) q*Y) (fact X*W) ≐ fact X*monus Y (q*W) := by
  ipra_rcases le_total q X as small | large with [hq,cover]
  · exact exact_excess q Y W _ (Primes.factorial_quotient q X hq small)
  · have h := le_trans cover (mul_le_mul_right W large)
    exact (mul_eq_zero_of_right (covered q Y W (fact X) hq h)).eqTrans
      (mul_eq_zero_of_right h).eqSymm

theorem subtract_weight (q Y W F : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (monus (quo F q*Y) (F*W)) (F*quo Y q) := by
  have pos := Common.pos_of_one_le hq
  have cover : Γ ⊢[PRAAx] le Y (q*succ (quo Y q)) :=
    le_of_lt (Division.lt_mul_succ_quo pos)
  have pay := Division.quo_mul_le (x := F) pos
  apply Order.monus_le_of_le_add
  ipra_le 𝔞 (quo F q)*sl cover + 𝔞 (succ (quo Y q))*sl pay + 𝔞 F*sl hw

/-- At common scale `F`, the positive part of (Y/p^e-W).
The two integers (Y,W) use the same weight denominator. -/
def positivePart (p e Y W F : PTm n) :=
  monus (quo F (pw p e)*Y) (F*W)

/-- When the prime power is in the factorial, division is exact.
This is the cleared rational value of the source positive part. -/
theorem positive_part_read (p e Y W X : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hX : Γ ⊢[PRAAx] le (pw p e) X) :
    Γ ⊢[PRAAx] pw p e*positivePart p e Y W (fact X) ≐
      fact X*monus Y (pw p e*W) :=
  exact_excess _ _ _ _ (Primes.factorial_quotient _ _ (pw_one_le hp e) hX)

/-- At or beyond the far cutoff, the allowed weight already pays the
entire positive part. The argument applies at any common scale. -/
theorem zero_at_cutoff (p e Y W F X : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hX : Γ ⊢[PRAAx] le X (pw p e))
    (hW : Γ ⊢[PRAAx] le Y (X*W)) :
    Γ ⊢[PRAAx] positivePart p e Y W F ≐ zero :=
  covered _ _ _ _ (pw_one_le hp e) (le_trans hW (mul_le_mul_right W hX))

def kernel (q C D F : PTm n) := monus (C*quo F q) (D*F)

/-- Clear an arbitrary ratio of the two weights. -/
theorem cleared (p e Y W C D F : PTm n) (ratio : Γ ⊢[PRAAx] D*Y ≐ C*W) :
    Γ ⊢[PRAAx] D*positivePart p e Y W F ≐ W*kernel (pw p e) C D F := by
  let u := quo F (pw p e)
  have numerator : Γ ⊢[PRAAx] D*(u*Y) ≐ W*(C*u) :=
    (by ipra_ring : Γ ⊢[PRAAx] D*(u*Y) ≐ u*(D*Y)).eqTrans
      ((congrMul (.eqRefl u) ratio).eqTrans (by ipra_ring))
  have denominator : Γ ⊢[PRAAx] D*(F*W) ≐ W*(D*F) := by ipra_ring
  unfold positivePart kernel
  exact (monus_scale (u*Y) (F*W) D).eqSymm.eqTrans
    ((congrMonus numerator denominator).eqTrans (monus_scale (C*u) (D*F) W))

/-- The positive part vanishes for ordered weights. -/
theorem zero_of_weight_order (p e Y W F : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (order : Γ ⊢[PRAAx] le Y W) :
    Γ ⊢[PRAAx] positivePart p e Y W F ≐ zero :=
  zero_at_cutoff p e Y W F one hp (pw_one_le hp e)
    (le_congr (.eqRefl _) (one_mul W).eqSymm order)

theorem kernel_read (q C N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (cover : Γ ⊢[PRAAx] le C N) :
    Γ ⊢[PRAAx] q*kernel q C one (fact N) ≐ fact N*monus C q := by
  have e := factorial_excess q C one N hq (le_congr (.eqRefl _) (Common.mul_one_right N).eqSymm cover)
  ipra_rw [Common.mul_one_right,Common.mul_one_right] at e
  unfold kernel
  ipra_rw [one_mul,mul_comm C (quo (fact N) q)]
  exact e

theorem kernel_scale (q C N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (cover : Γ ⊢[PRAAx] le C N) :
    Γ ⊢[PRAAx] fact C*kernel q C one (fact N) ≐ fact N*kernel q C one (fact C) := by
  apply Common.mul_cancel_eq (pos_of_one_le hq)
  ipra_lc 𝔞 (fact C) * natEq (kernel_read q C N hq cover) -
    𝔞 (fact N) * natEq (kernel_read q C C hq (le_refl _))

/-- The source and cutoff factorials represent the same finite
smoothing factor. The tail branch pays an exactly zero term. -/
theorem same_fraction (p e C N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (cover : Γ ⊢[PRAAx] le C N) :
    let q := pw p e
    Γ ⊢[PRAAx] fact C*kernel q C one (fact N) ≐ fact N*kernel q C one (fact C) :=
  kernel_scale _ _ _ (pw_one_le hp e) cover

#print axioms factorial_excess
#print axioms positive_part_read
#print axioms subtract_weight
#print axioms cleared
#print axioms same_fraction

end LeanProofs.IPRA.AnalyticNumberTheory.FactorialExcess
