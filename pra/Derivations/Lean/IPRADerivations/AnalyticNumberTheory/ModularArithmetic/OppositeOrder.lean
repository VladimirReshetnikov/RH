import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NegativePower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderDivides
import IPRADerivations.Core.InductTactics

/-! # Detecting short odd powers congruent to minus one

For odd e, the congruence p^e = -1 modulo q holds precisely when
the order of -p divides e. An even order excludes every hit.
An odd order is itself the first hit. This includes q = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.OppositeOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord order_dvd_of_pow pw_rem_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open ModularArithmetic (negativePower subst_negativePower minus_one_add)
open LeanProofs.IPRA.Division (rem_add_congr_all rem_mul_congr_all)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def order (p q : PTm n) := ord (negativePower p q one) q
ipra_subst order [ord,Order.mu,Search.mu,Totient.phi,subst_negativePower,subst_ap2,subst_pairT]

/-- Every odd hit e has p^(e-1) at least L. -/
def test (p q L : PTm n) : Fm PTm n :=
  dvd two (order p q) ⋎ le L (pw p (pred (order p q)))
ipra_subst test [subst_order,dvd,rem,pw,subst_ap2,PTm.subst_pred]

theorem opposite (p q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] dvd q (p+negativePower p q one) := by
  have pos := Common.pos_of_one_le hq
  have eq : Γ ⊢[PRAAx] p+monus q one*pw p one ≐ q*p := by
    ipra_lc 𝔞 (monus q one) * natEq (pw_one p) + 𝔞 p * natEq (minus_one_add q pos)
  unfold negativePower
  exact (rem_add_congr_all (.eqRefl (rem p q)) (Division.rem_idempotent pos)).eqTrans
    (dvd_of_multiple eq)

theorem opposite_unit {p g q : PTm n}
    (cop : Γ ⊢[PRAAx] gcd p q ≐ one) (opp : Γ ⊢[PRAAx] dvd q (p+g)) :
    Γ ⊢[PRAAx] gcd g q ≐ one := by
  have parts := Gcd.gcd_dvd_all (Γ := Γ) g q
  have lhs := dvd_sub_all (dvd_trans_all parts.andE₂ opp) parts.andE₁
  exact dvd_antisymm (dvd_congr cop (gcd_greatest_of_dvd lhs parts.andE₂))
    (dvd_of_multiple (one_mul _).eqSymm)

theorem odd_opposite {p g q : PTm n} (i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (opp : Γ ⊢[PRAAx] dvd q (p+g)) :
    Γ ⊢[PRAAx] dvd q (pw p (succ (two*i)) + pw g (succ (two*i))) := by
  have split (a : PTm n) : Γ ⊢[PRAAx] pw a (two*i) ≐ pw (a*a) i :=
    (pw_pow a two i).eqSymm.eqTrans (congrAp2 powF (.eqRefl i) (Common.pw_two a))
  have same := (rem_of_eq (M := q) (split p)).eqTrans
    ((pw_rem_congr (Common.pos_of_one_le hq) (rem_square_of_dvd_add opp) i).eqTrans
      (rem_of_eq (split g).eqSymm))
  refine (rem_of_eq (congrAdd (pw_succ p _) (pw_succ g _))).eqTrans ?_
  refine (rem_add_congr_all (rem_mul_congr_all same (.eqRefl (rem p q)))
    (.eqRefl (rem (pw g (two*i)*g) q))).eqTrans ?_
  exact dvd_congr (by ipra_ring) (dvd_mul_all (pw g (two*i)) opp)

theorem hit_iff (p q i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (cop : Γ ⊢[PRAAx] gcd p q ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (dvd q (pw p (succ (two*i))+one))
      (dvd (order p q) (succ (two*i))) := by
  have pos := Common.pos_of_one_le hq
  have pair := opposite p q hq
  have unit := opposite_unit cop pair
  have both := odd_opposite i hq pair
  refine .andI ?_ ?_
  · ipra_enter [hit] with [pos,unit,both]
    exact order_dvd_of_pow unit pos (rem_of_balanced_add pos (add_comm _ _) (add_comm _ _)
      (.eqRefl _) (both.eqTrans hit.eqSymm))
  · ipra_enter [dv] with [pos,unit,both]
    have h := OrderDivides.pow_of_order_dvd unit pos dv
    exact (rem_add_congr_all (.eqRefl (rem (pw p (succ (two*i))) q)) h.eqSymm).eqTrans both

theorem power_lower (p q L i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd p q ≐ one)
    (gate : Γ ⊢[PRAAx] test p q L) (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one)) :
    Γ ⊢[PRAAx] le L (pw p (two*i)) := by
  have div := (hit_iff p q i hq cop).andE₁.impE hit
  unfold test at gate
  ipra_cases gate as [even,large] with [hp,div]
  · have bad := dvd_trans_all even div
    have sum := dvd_congr (x' := one+two*i) (by ipra_ring) bad
    exact .botE _ ((Common.not_dvd_one (le_refl two)).impE
      (dvd_sub_all sum (dvd_of_multiple (.eqRefl (two*i)))))
  · have bound := dvd_le_of_pos div (Common.succ_pos _)
    have before := Common.le_of_lt_succ (le_congr (Common.succ_pos _) (.eqRefl _) bound)
    exact le_trans large (pw_le_pw_exp hp before)

theorem hit_covers (p q L i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le one q) (cop : Γ ⊢[PRAAx] gcd p q ≐ one)
    (gate : Γ ⊢[PRAAx] test p q L) (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one)) :
    Γ ⊢[PRAAx] le (p*L) (pw p (succ (two*i))) :=
  le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm)
    (mul_le_mul_left p (power_lower p q L i hp hq cop gate hit))

/-- If the test fails, half the order indexes a short hit. -/
theorem test_or_short_hit (p q L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (cop : Γ ⊢[PRAAx] gcd p q ≐ one) :
    let i := half (order p q)
    Γ ⊢[PRAAx] test p q L ⋎
      ((order p q ≐ succ (two*i)) ⋏ lt (pw p (two*i)) L ⋏ dvd q (pw p (succ (two*i))+one)) := by
  intro i
  unfold test
  ipra_cases (even_or_odd (order p q)) as [ev,od] with [hq,cop]
  · exact .orI₁ (.orI₁ (dvd_of_multiple ev))
  · have e := od.eqTrans (succ_eq_add_one _).eqSymm
    have div := dvd_congr e (dvd_refl _)
    have hit := (hit_iff p q i hq cop).andE₂.impE div
    have predEq := (congrPred e).eqTrans (pred_succ _)
    ipra_cases (lt_or_le (pw p (two*i)) L) as [short,late] with [predEq,e,hit]
    · exact .orI₂ (.andI e (.andI short hit))
    · exact .orI₁ (.orI₂ (le_congr (.eqRefl _) (congrAp2 powF predEq.eqSymm (.eqRefl p)) late))

#print axioms subst_test
#print axioms hit_iff
#print axioms power_lower
#print axioms hit_covers
#print axioms test_or_short_hit

end LeanProofs.IPRA.AnalyticNumberTheory.OppositeOrder
