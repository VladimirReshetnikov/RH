import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LinearCombination
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderCertificates

/-! # The integer part of a two-cutoff reciprocal weight

For `1 ≤ X ≤ Y` and `1 ≤ j ≤ Y`, scale the difference of the two clipped
reciprocal weights by `X Y`. Its integer part counts the integers `r`
with `X < r ≤ Y` and `r j ≤ X Y`. The discarded fraction has denominator `j`. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.RangeMaximum
  (maxT le_maxT_l maxT_le maxT_eq_left maxT_eq_right subst_maxT)
open Primes (factorial_quotient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clearing `(1/j − 1/X)₊` by `X·X!`. -/
def clipped (X j : PTm n) := monus (X*quo (fact X) j) (fact X)

/-- Integer multiplicity at scale `X·Y`. -/
def width (X Y j : PTm n) := monus (quo (X*Y) (maxT X j)) X

ipra_subst clipped [fact,quo]
ipra_subst width [quo,subst_maxT]

private theorem clipped_read (X j : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (small : Γ ⊢[PRAAx] le j X) :
    Γ ⊢[PRAAx] j*clipped X j+j*fact X ≐ X*fact X := by
  have div := factorial_quotient j X hj small
  have paid := eq_add_of_le (le_congr div (.eqRefl _) (mul_le_mul_right (quo (fact X) j) small))
  ipra_lc [clipped] 𝔞 X*natEq div - 𝔞 j*natEq paid

theorem width_le (X Y j : PTm n) (hx : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (width X Y j) Y := by
  have d := le_maxT_l (Γ := Γ) X j
  have paid := Division.mul_quo_le (x := X*Y) (Common.pos_of_one_le (le_trans hx d))
  exact le_trans (Common.monus_le_self _ _) (Common.mul_cancel_le hx
    (le_trans (mul_le_mul_right _ d) paid))

/-- The unrounded weight equals the integer width plus the remainder
of `X Y` modulo `max X j`, divided by `j`. -/
theorem exact_width (X Y j : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hxy : Γ ⊢[PRAAx] le X Y) (hj : Γ ⊢[PRAAx] le one j) (hjy : Γ ⊢[PRAAx] le j Y) :
    let A := fact X
    let B := fact Y
    let r := rem (X*Y) (maxT X j)
    Γ ⊢[PRAAx] (j*(A*B*width X Y j+Y*B*clipped X j)+A*B*r ≐ j*(X*A*clipped Y j)) ⋏
      lt r j := by
  intro A B r
  have far := clipped_read Y j hj hjy
  have hw := le_trans hx (le_maxT_l X j)
  have hd := Common.pos_of_one_le hw
  ipra_cases (le_total j X) as [small,large] with [hj,hxy,hjy,far,hw,hd]
  · have near := clipped_read X j hj small
    have div := div_mod_unique_at hd
      ((congrMul (maxT_eq_left small) (.eqRefl Y)).eqSymm.eqTrans (add_zero _).eqSymm) hw
    have full := (eq_add_of_le (le_congr (.eqRefl _) div.andE₁.eqSymm hxy)).eqSymm.eqTrans div.andE₁
    refine .andI ?_ (lt_congr div.andE₂.eqSymm (.eqRefl _) hj)
    ipra_lc [A,B,r,width] 𝔞 (Y*B)*natEq near - 𝔞 (X*A)*natEq far +
      𝔞 (j*A*B)*natEq full + 𝔞 (A*B)*natEq div.andE₂
  · have z : _ ⊢[PRAAx] clipped X j ≐ zero := le_trans (mul_le_mul_right _ large)
      (Division.mul_quo_le (Common.pos_of_one_le hj))
    have low := Division.le_quo_of_mul_le hd
      (le_congr (.eqRefl _) (mul_comm Y X) (mul_le_mul_right X (maxT_le hxy hjy)))
    have div := div_mod_at (x := X*Y) hd
    have read := div.andE₁.eqTrans
      (congrAdd (congrMul (maxT_eq_right large) (eq_add_of_le low)) (.eqRefl _))
    refine .andI ?_ (lt_congr (.eqRefl _) (maxT_eq_right large) div.andE₂)
    ipra_lc [A,B,r,width] 𝔞 (j*Y*B)*natEq z - 𝔞 (X*A)*natEq far - 𝔞 (A*B)*natEq read

theorem bracket (X Y j : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hxy : Γ ⊢[PRAAx] le X Y) (hj : Γ ⊢[PRAAx] le one j) (hjy : Γ ⊢[PRAAx] le j Y) :
    let A := fact X
    let B := fact Y
    Γ ⊢[PRAAx] le (A*B*width X Y j+Y*B*clipped X j) (X*A*clipped Y j) ⋏
      le (X*A*clipped Y j) (A*B*succ (width X Y j)+Y*B*clipped X j) := by
  intro A B
  have read := exact_width X Y j hx hxy hj hjy
  refine .andI (Common.mul_cancel_le hj (le_of_eq_add read.andE₁.eqSymm))
    (Common.mul_cancel_le hj ?_)
  ipra_le [A,B] 𝔞 (A*B)*sl (le_of_lt read.andE₂) with natEq read.andE₁

/-- At a positive index, `width` is the smaller of `Y ∸ X` and `⌊XY/j⌋ ∸ X`.
The maximum in the divisor implements that minimum with just one quotient. -/
theorem width_min (X Y j : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hj : Γ ⊢[PRAAx] le one j) :
    let a := monus Y X
    let b := monus (quo (X*Y) j) X
    Γ ⊢[PRAAx] ((width X Y j ≐ a) ⋏ le a b) ⋎ ((width X Y j ≐ b) ⋏ le b a) := by
  intro a b
  ipra_cases (le_total j X) as [small,large] with [hx,hj]
  · have div := Division.quo_eq_mul (Common.pos_of_one_le hx) (.eqRefl (X*Y))
    have q := Division.le_quo_of_mul_le (Common.pos_of_one_le hj) (mul_le_mul_right Y small)
    exact .orI₁ (.andI (congrMonus
      ((congrAp2 quoF (.eqRefl (X*Y)) (maxT_eq_left small)).eqTrans div) (.eqRefl X))
      (Order.monus_le_of_le_add (le_trans q (Common.le_add_monus _ _))))
  · have paid := Division.mul_quo_le (x := X*Y) (Common.pos_of_one_le hj)
    have q := Common.mul_cancel_le hx (le_trans (mul_le_mul_right _ large) paid)
    exact .orI₂ (.andI (congrMonus (congrAp2 quoF (.eqRefl (X*Y)) (maxT_eq_right large)) (.eqRefl X))
      (Order.monus_le_of_le_add (le_trans q (Common.le_add_monus _ _))))

#print axioms width_min

#print axioms exact_width
#print axioms bracket

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
