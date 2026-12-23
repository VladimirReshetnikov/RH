import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.HalfPeriodBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.ChineseRemainder

/-! # The two halves are invariant under multiplication by p

If U is even and p+1 is an odd multiple of U, multiplication by
p preserves the half-period bit on odd labels. Negation reverses
it. The assertions apply at every multiple of the period 2U. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.HalfPeriodBit

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem opposite_sum (d x v : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (pos : Γ ⊢[PRAAx] le one (rem x d)) (pair : Γ ⊢[PRAAx] dvd d (v+x)) :
    Γ ⊢[PRAAx] rem x d + rem v d ≐ d := by
  have h := Common.pos_of_one_le hd
  have bound := (div_mod_at (x := x) h).andE₂
  have eq := eq_add_of_le (le_of_lt bound)
  have lo : Γ ⊢[PRAAx] lt (monus d (rem x d)) d := by ipra_le sl pos with natEq eq
  have read : Γ ⊢[PRAAx] rem v d ≐ rem (monus d (rem x d)) d := by
    refine rem_of_balanced_add h (.eqRefl (v+x)) ((add_comm _ _).eqTrans eq.eqSymm)
      (Division.rem_idempotent h).eqSymm ?_
    exact pair.eqTrans (dvd_refl d).eqSymm
  exact (congrAdd (.eqRefl _) (read.eqTrans (Division.div_mod_of_lt h lo).andE₂)).eqTrans eq.eqSymm

private theorem away {U x : PTm n} (odd : Γ ⊢[PRAAx] rem x two ≐ one)
    (even : Γ ⊢[PRAAx] dvd two U) :
    Γ ⊢[PRAAx] le one (rem x (two*U)) ⋏ neg (rem x (two*U) ≐ U) := by
  have oddR := (rem_rem_of_dvd (x := x) (dvd_mul_all U (dvd_refl two))).eqTrans odd
  have first : Γ ⊢[PRAAx] le one (rem x (two*U)) := by
    refine .orE (zero_or_succ (rem x (two*U))) ?_ (Common.one_le_of_pos .hyp0)
    exact succ_ne_zero' _ (a := zero) (oddR.wk.eqSymm.eqTrans ((rem_of_eq .hyp0).eqTrans (rem_zero _)))
  refine .andI first (.impI ?_)
  exact succ_ne_zero' _ (a := zero) (oddR.wk.eqSymm.eqTrans ((rem_of_eq .hyp0).eqTrans even.wk))

theorem mark_neg (U x v : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (even : Γ ⊢[PRAAx] dvd two U) (odd : Γ ⊢[PRAAx] rem x two ≐ one)
    (pair : Γ ⊢[PRAAx] dvd (two*U) (v+x)) :
    Γ ⊢[PRAAx] mark U x + mark U v ≐ one := by
  have side := away odd even
  have total := opposite_sum _ x v (Common.one_le_two_mul _ hU) side.andE₁ pair
  ipra_rcases lt_or_le (rem x (two*U)) U as low | high with [side,total]
  · have hv : lt (rem x (two*U)) U :: Γ ⊢[PRAAx] le U (rem v (two*U)) := by ipra_le sl (le_of_lt low) with natEq total
    exact (congrAdd (mark_zero low) (mark_one hv)).eqTrans (zero_add _)
  · have hi := Order.lt_of_le_of_ne high (Order.ne_symm side.andE₂)
    have hv : le U (rem x (two*U)) :: Γ ⊢[PRAAx] lt (rem v (two*U)) U := by ipra_le sl hi with -natEq total
    exact (congrAdd (mark_one high) (mark_zero hv)).eqTrans (add_zero _)

theorem mark_congr {U D x y : PTm n}
    (period : Γ ⊢[PRAAx] dvd (two*U) D) (same : Γ ⊢[PRAAx] rem x D ≐ rem y D) :
    Γ ⊢[PRAAx] mark U x ≐ mark U y := by
  unfold mark
  ipra_rw [rem_congr_of_dvd period same]

private theorem odd_mul {x y : PTm n}
    (a : Γ ⊢[PRAAx] rem x two ≐ one) (b : Γ ⊢[PRAAx] rem y two ≐ one) :
    Γ ⊢[PRAAx] rem (x*y) two ≐ one := by
  have oneR : Γ ⊢[PRAAx] rem one two ≐ one :=
    (Division.div_mod_of_lt Common.two_pos (le_refl two)).andE₂
  exact (Division.rem_mul_congr_all (a.eqTrans oneR.eqSymm) (b.eqTrans oneR.eqSymm)).eqTrans
    ((rem_of_eq (one_mul _)).eqTrans oneR)

theorem mark_mul (U p x : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (even : Γ ⊢[PRAAx] dvd two U) (odd : Γ ⊢[PRAAx] rem x two ≐ one)
    (hp : Γ ⊢[PRAAx] rem p two ≐ one)
    (hit : Γ ⊢[PRAAx] dvd U (p+one)) (miss : Γ ⊢[PRAAx] neg (dvd (two*U) (p+one))) :
    Γ ⊢[PRAAx] mark U (x*p) ≐ mark U x := by
  let d := two*U
  let v := monus d one * (x*p)
  have size : Γ ⊢[PRAAx] le one d := Common.one_le_two_mul U hU
  have pair : Γ ⊢[PRAAx] dvd d (v+x*p) := by
    apply dvd_of_multiple (k := x*p)
    ipra_lc [v] -𝔞 (x*p)*natEq (eq_add_of_le size)
  have a := mark_neg U _ v hU even (odd_mul odd hp) pair
  have b := mark_flip U d x p v hU (dvd_refl _) odd hit miss pair
  ipra_lc natEq a - natEq b

theorem mark_pow (U p x i : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (even : Γ ⊢[PRAAx] dvd two U) (odd : Γ ⊢[PRAAx] rem x two ≐ one)
    (hp : Γ ⊢[PRAAx] rem p two ≐ one)
    (hit : Γ ⊢[PRAAx] dvd U (p+one)) (miss : Γ ⊢[PRAAx] neg (dvd (two*U) (p+one))) :
    Γ ⊢[PRAAx] mark U (x*pw p i) ≐ mark U x := by
  ipra_induct i using [subst_mark,pw,subst_ap2]
  · ipra_rw [pw_zero,Common.mul_one_right] using [subst_mark]
  · ipra_step [ih] with [hU,even,odd,hp,hit,miss] using [subst_mark,pw,neg,dvd,rem,subst_ap2]
    ipra_scope j sh Δ shifting [U,p,x]
    have ox := odd_mul odd (ModularArithmetic.odd_power p' j hp)
    ipra_rw [pw_succ,← mul_assoc] using [subst_mark]
    exact (mark_mul _ _ _ hU even ox hp hit miss).eqTrans ih

#print axioms opposite_sum
#print axioms mark_neg
#print axioms mark_congr
#print axioms mark_mul
#print axioms mark_pow

end LeanProofs.IPRA.AnalyticNumberTheory.HalfPeriodBit
