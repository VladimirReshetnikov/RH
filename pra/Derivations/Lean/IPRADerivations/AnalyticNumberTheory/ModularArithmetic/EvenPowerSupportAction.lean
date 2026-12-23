import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrder

/-! # Even translates under an odd power congruent to minus one

When p^e is congruent to minus one, p^(2e) returns to one.
Reduction of the translating index modulo e shows that every even
translate has the same support bit. For odd e this includes every
negative odd translate, whereas minus one itself is excluded for q > 2. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Division (rem_add_congr_all rem_mul_congr_all)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem period (p q e : PTm n) (hit : Γ ⊢[PRAAx] dvd q (pw p e+one)) :
    Γ ⊢[PRAAx] rem (pw p (two*e)) q ≐ rem one q :=
  (rem_of_eq (Common.pw_double p e)).eqTrans
    ((rem_square_of_dvd_add hit).eqTrans (rem_of_eq (one_mul _)))

private theorem repeat_period (p q e i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (per : Γ ⊢[PRAAx] rem (pw p (two*e)) q ≐ rem one q) :
    Γ ⊢[PRAAx] rem (pw p (two*(e*i))) q ≐ rem one q := by
  have eq : Γ ⊢[PRAAx] pw p (two*(e*i)) ≐ pw (pw p (two*e)) i :=
    (congrPw (.eqRefl p) (mul_assoc _ _ _).eqSymm).eqTrans (pw_pow _ _ _).eqSymm
  exact (rem_of_eq eq).eqTrans ((Order.pw_rem_congr (Common.pos_of_one_le hq) per i).eqTrans
    (rem_of_eq (pw_base_one i)))

private theorem skip_period (p q e x i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (per : Γ ⊢[PRAAx] rem (pw p (two*e)) q ≐ rem one q) :
    Γ ⊢[PRAAx] rem (x*pw p (two*(e*i))) q ≐ rem x q :=
  (rem_mul_congr_all (.eqRefl _) (repeat_period p q e i hq per)).eqTrans
    (rem_of_eq (Common.mul_one_right x))

private theorem compose (p x i k : PTm n) :
    Γ ⊢[PRAAx] x*pw p (two*(i+k)) ≐ x*pw p (two*i)*pw p (two*k) :=
  (congrMul (.eqRefl _) ((congrPw (.eqRefl p) (mul_add _ _ _)).eqTrans
    (pw_add _ _ _))).eqTrans (mul_assoc _ _ _).eqSymm

/-- Reduction modulo the period removes the range condition on the witness. -/
theorem support_of_translate (p q e x i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (he : Γ ⊢[PRAAx] le one e) (per : Γ ⊢[PRAAx] rem (pw p (two*e)) q ≐ rem one q)
    (hit : Γ ⊢[PRAAx] rem (x*pw p (two*i)) q ≐ rem one q) :
    Γ ⊢[PRAAx] support p q e x ≐ one := by
  have d := div_mod_at (x := i) (Common.pos_of_one_le he)
  have split := (congrMul (.eqRefl x) (congrPw (.eqRefl p) (congrMul (.eqRefl two) d.andE₁))).eqTrans
    (compose p x _ _)
  have cut := skip_period p q e x (quo i e) hq per
  exact support_of_hit p q e x (rem i e) d.andE₂
    ((rem_mul_congr_all cut.eqSymm (.eqRefl _)).eqTrans ((rem_of_eq split.eqSymm).eqTrans hit))

private theorem pullback (p q e x y i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (he : Γ ⊢[PRAAx] le one e) (per : Γ ⊢[PRAAx] rem (pw p (two*e)) q ≐ rem one q)
    (route : Γ ⊢[PRAAx] rem y q ≐ rem (x*pw p (two*i)) q)
    (live : Γ ⊢[PRAAx] support p q e y ≐ one) :
    Γ ⊢[PRAAx] support p q e x ≐ one := by
  apply support_of_translate p q e x (i+index p q e y) hq he per
  exact (rem_of_eq (compose p x _ _)).eqTrans
    ((rem_mul_congr_all route.eqSymm (.eqRefl _)).eqTrans (witness p q e y live).andE₂)

theorem even_action (p q e x y i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (he : Γ ⊢[PRAAx] le one e) (per : Γ ⊢[PRAAx] rem (pw p (two*e)) q ≐ rem one q)
    (route : Γ ⊢[PRAAx] rem y q ≐ rem (x*pw p (two*i)) q) :
    Γ ⊢[PRAAx] support p q e x ≐ support p q e y := by
  have off : Γ ⊢[PRAAx] e*i ≐ i+pred e*i := by ipra_lc 𝔞 i * natEq (Common.pos_of_one_le he)
  have split := (congrMul (.eqRefl x) (congrPw (.eqRefl p) (congrMul (.eqRefl two) off))).eqTrans
    (compose p x _ _)
  have back : Γ ⊢[PRAAx] rem x q ≐ rem (y*pw p (two*(pred e*i))) q :=
    (skip_period p q e x i hq per).eqSymm.eqTrans
      ((rem_of_eq split).eqTrans (rem_mul_congr_all route.eqSymm (.eqRefl _)))
  ipra_cases (support_bit p q e x) as [offX,onX] with [hq,he,per,route,back]
  · ipra_cases (support_bit p q e y) as [offY,onY] with [hq,he,per,route,offX]
    · exact offX.eqTrans offY.eqSymm
    · exact (pullback p q e x y i hq he per route onY).eqTrans onY.eqSymm
  · exact onX.eqTrans (pullback p q e y x _ hq he per back onX).eqSymm

/-- Negative odd translates are even translates when e is odd. -/
theorem action (p q j x y i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*j))+one))
    (route : Γ ⊢[PRAAx] dvd q (x*pw p (succ (two*i))+y)) :
    Γ ⊢[PRAAx] support p q (succ (two*j)) x ≐ support p q (succ (two*j)) y := by
  let e := succ (two*j)
  let v := x*pw p (succ (two*i))
  have expand : Γ ⊢[PRAAx] v*pw p e+v ≐ (pw p e+one)*v := by ipra_ring
  have sign := rem_of_balanced_add (Common.pos_of_one_le hq) (add_comm y v) expand
    (.eqRefl _) (route.eqTrans (dvd_mul_all v hit).eqSymm)
  have exp : Γ ⊢[PRAAx] two*succ (i+j) ≐ succ (two*i)+e := by unfold e; ipra_ring
  have step : Γ ⊢[PRAAx] x*pw p (two*succ (i+j)) ≐ v*pw p e :=
    (congrMul (.eqRefl x) ((congrPw (.eqRefl p) exp).eqTrans (pw_add _ _ _))).eqTrans
      (mul_assoc _ _ _).eqSymm
  exact even_action p q e x y (succ (i+j)) hq (Common.one_le_succ _) (period p q e hit)
    (sign.eqTrans (rem_of_eq step.eqSymm))

/-- Every supported label is an e-th root of unity. -/
theorem root (p q e x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (per : Γ ⊢[PRAAx] rem (pw p (two*e)) q ≐ rem one q)
    (live : Γ ⊢[PRAAx] support p q e x ≐ one) :
    Γ ⊢[PRAAx] rem (pw x e) q ≐ rem one q := by
  let i := index p q e x
  have power := (Order.pw_rem_congr (Common.pos_of_one_le hq) (witness p q e x live).andE₂ e).eqTrans
    (rem_of_eq (pw_base_one e))
  have exp : Γ ⊢[PRAAx] two*i*e ≐ two*(e*i) := by ipra_ring
  have inner := (pw_pow p (two*i) e).eqTrans (congrPw (.eqRefl p) exp)
  have unit := (rem_of_eq inner).eqTrans (repeat_period p q e i hq per)
  refine (rem_of_eq (Common.mul_one_right (pw x e)).eqSymm).eqTrans ?_
  exact (rem_mul_congr_all (.eqRefl _) unit.eqSymm).eqTrans
    ((rem_of_eq (pw_mul_bases x (pw p (two*i)) e).eqSymm).eqTrans power)

theorem excludes_minus (p q j x : PTm n) (hq : Γ ⊢[PRAAx] lt two q)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*j))+one)) (minus : Γ ⊢[PRAAx] dvd q (x+one)) :
    Γ ⊢[PRAAx] support p q (succ (two*j)) x ≐ zero := by
  have pos := le_trans Common.one_le_two (le_of_lt hq)
  ipra_cases (support_bit p q (succ (two*j)) x) as [off,live] with [hq,hit,minus,pos]
  · exact off
  · have unit := root p q _ x pos (period p q _ hit) live
    have pair := OppositeOrder.odd_opposite j pos minus
    have bad := (rem_add_congr_all unit (rem_of_eq (pw_base_one _))).eqSymm.eqTrans pair
    exact .botE _ ((Common.not_dvd_of_lt Common.one_le_two hq).impE (dvd_congr (by ipra_ring) bad))

#print axioms period
#print axioms support_of_translate
#print axioms even_action
#print axioms action
#print axioms root
#print axioms excludes_minus

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
