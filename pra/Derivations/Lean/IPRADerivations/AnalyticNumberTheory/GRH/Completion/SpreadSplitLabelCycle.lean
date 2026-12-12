import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelOrbitBound

/-! Compose rotations of exponents modulo p^N − 1.
The inverse shift N − j is shortened to zero when j is
zero. The argument also covers the modulus one. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

theorem rotate_zero (p m a : PTm n) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] rotate p m a zero ≐ a := by
  unfold rotate
  ipra_rw [pw_zero,Common.mul_one_right]
  exact (Division.div_mod_of_lt (Foundations.MixedRadix.pos_of_lt ha) ha).andE₂

theorem rotate_add (p m a i j : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rotate p m (rotate p m a i) j ≐ rotate p m a (i+j) := by
  have pos := Common.pos_of_one_le hm
  refine (rem_mul_congr pos (rem_rem' (a*pw p i) pos) (.eqRefl (rem (pw p j) m))).eqTrans ?_
  unfold rotate
  ipra_rw [pw_add]
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

theorem rotate_full (p m N a : PTm n)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] rotate p m a N ≐ a := by
  have pos := Foundations.MixedRadix.pos_of_lt ha
  have e : Γ ⊢[PRAAx] a*pw p N ≐ a+m*a := by ipra_rw [q]; ipra_ring
  exact (congrAp2 remF e (.eqRefl _)).eqTrans ((rem_add_mul' pos).eqTrans
    (Division.div_mod_of_lt pos ha).andE₂)

theorem orbit_refl (p m N a : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt a m) : Γ ⊢[PRAAx] orbit p m N a a :=
  in_orbit _ _ _ _ _ zero hn (rotate_zero _ _ _ ha)

theorem orbit_add (p m N a i j : PTm n)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (ha : Γ ⊢[PRAAx] lt a m)
    (hi : Γ ⊢[PRAAx] le i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] orbit p m N a (rotate p m a (i+j)) := by
  ipra_cases (lt_or_le (i+j) N) as [small,wrap] with [q,ha,hi,hj]
  · exact in_orbit _ _ _ _ _ _ small (.eqRefl _)
  · have e := eq_add_of_le wrap
    have hk : le N (i+j) :: Γ ⊢[PRAAx] lt (monus (i+j) N) N := by ipra_le! with [hi,hj,e]
    refine in_orbit _ _ _ _ _ _ hk ?_
    have r := rotate_add p m a N (monus (i+j) N) (lt_of_le_of_lt (zero_le _) ha)
    ipra_rw [rotate_full _ _ _ _ q ha,e.eqSymm] at r using [subst_rotate]
    exact r

theorem reverse (p m N a b : PTm n)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (ha : Γ ⊢[PRAAx] lt a m)
    (h : Γ ⊢[PRAAx] orbit p m N a b) : Γ ⊢[PRAAx] orbit p m N b a := by
  ipra_obtain ⟨hj,e⟩ := slot_at _ _ _ _ _ h
  have hb : Γ ⊢[PRAAx] lt b m := lt_congr e (.eqRefl _)
    (div_mod_at (Foundations.MixedRadix.pos_of_lt ha)).andE₂
  have f := eq_add_of_le (le_of_lt hj)
  have k : Γ ⊢[PRAAx] le (monus N (slot p m N a b)) N := Common.monus_le_self _ _
  have u := orbit_add p m N b _ zero q hb k (lt_of_le_of_lt (zero_le _) hj)
  ipra_rw [add_zero] at u using [subst_orbit,subst_rotate]
  have r : Γ ⊢[PRAAx] rotate p m b (monus N (slot p m N a b)) ≐ a := by
    refine .eqTrans ?_ (rotate_full _ _ _ _ q ha)
    have g := rotate_add p m a (slot p m N a b) (monus N (slot p m N a b))
      (lt_of_le_of_lt (zero_le _) ha)
    ipra_rw [e,f.eqSymm] at g using [subst_rotate]
    exact g
  ipra_rw [r] at u using [subst_orbit]
  exact u

#print axioms rotate_full
#print axioms orbit_refl
#print axioms orbit_add
#print axioms reverse

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
