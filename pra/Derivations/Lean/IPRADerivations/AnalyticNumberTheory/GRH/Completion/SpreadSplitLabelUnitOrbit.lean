import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelPeriod

/-! Transport coprimality along an orbit by reversing the
rotation. Thus every slot of every listed orbit is a unit.
The argument does not exclude the trivial multiplicative group. -/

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
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

theorem orbit_small (p m N a b : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (h : Γ ⊢[PRAAx] orbit p m N a b) :
    Γ ⊢[PRAAx] lt b m :=
  lt_congr (slot_at p m N a b h).andE₂ (.eqRefl _)
    (div_mod_at (Foundations.MixedRadix.pos_of_lt ha)).andE₂

theorem orbit_unit (p m N a b : PTm n) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (ha : Γ ⊢[PRAAx] lt a m) (u : Γ ⊢[PRAAx] gcd a m ≐ one)
    (h : Γ ⊢[PRAAx] orbit p m N a b) : Γ ⊢[PRAAx] gcd b m ≐ one := by
  have hb := orbit_small _ _ _ _ _ ha h
  have e := (slot_at _ _ _ _ _ (reverse _ _ _ _ _ q ha h)).andE₂
  ipra_cases (lt_or_le one m) as [large,small] with [ha,hb,u,e]
  · have g := (congrGcd e (.eqRefl m)).eqTrans u
    have f := Euler.cop_of_rem large g
    exact Euler.cop_of_mul large ((congrGcd (mul_comm _ _) (.eqRefl m)).eqTrans f)
  · have eq : le m one :: Γ ⊢[PRAAx] b ≐ a := by
      apply le_antisymm <;> ipra_le! with [ha,hb,small]
    exact (congrGcd eq (.eqRefl _)).eqTrans u

theorem leader_unit (p m N a : PTm n) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (hn : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a m) (u : Γ ⊢[PRAAx] gcd a m ≐ one) :
    let b := leader p m N a
    Γ ⊢[PRAAx] lt b m ⋏ gcd b m ≐ one ⋏ leader p m N b ≐ b := by
  ipra_obtain ⟨hb,h⟩ := leader_at _ _ _ _ hn ha
  exact .andI hb (.andI (orbit_unit _ _ _ _ _ q ha u h)
    ((leader_iff _ _ _ _ _ q hn ha hb).andE₂.impE h).eqSymm)

#print axioms orbit_unit
#print axioms leader_unit

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
