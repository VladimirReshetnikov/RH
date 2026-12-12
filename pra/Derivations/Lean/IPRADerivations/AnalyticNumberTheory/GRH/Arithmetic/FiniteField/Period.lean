import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Power
import IPRADerivations.Core.Pigeonhole
import IPRADerivations.Foundations.BoundedReflection

/-! Search the powers of a nonzero residue for the first
positive return to one. A repeated power gives such a return
by cancellation. This does not yet use a group order formula. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_intro ex_elim ex_least)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def args (p d H a : PTm n) := pairT p (pairT d (pairT H a))
def powers : PTm 2 :=
  power (fstT (var 1)) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

def returns : PTm 2 := eqb (inst2 powers (succ (var 0)) (var 1)) one
def order (p d H a : PTm n) := succ (wit returns (pw p d) (args p d H a))

ipra_subst args
ipra_subst order [wit]

theorem powers_at (p d H a i : PTm n) :
    Γ ⊢[PRAAx] inst2 powers i (args p d H a) ≐ power p d H a i := by
  unfold args
  ipra_eval [powers,subst_power]

theorem returns_at (p d H a i : PTm n) :
    Γ ⊢[PRAAx] inst2 returns i (args p d H a) ≐ eqb (power p d H a (succ i)) one := by
  ipra_eval [returns,subst_inst2]
  ipra_rw [powers_at]

variable {p d H a i j : PTm n}

theorem repeat_gap (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (leij : Γ ⊢[PRAAx] le i j) (e : Γ ⊢[PRAAx] power p d H a i ≐ power p d H a j) :
    Γ ⊢[PRAAx] power p d H a (monus j i) ≐ one := by
  refine cancel h (power_mem h ha i) (power_lt h _ _) (identity h).andE₁ ?_
  have r := (power_add h ha.andE₁ i (monus j i)).eqSymm
  ipra_rw [(eq_add_of_le leij).eqSymm] at r using [subst_power]
  exact r.eqTrans (e.eqSymm.eqTrans (right_one h (power_lt h a i)).eqSymm)

theorem returns_yes (p d H a i : PTm n) (e : Γ ⊢[PRAAx] power p d H a (succ i) ≐ one) :
    Γ ⊢[PRAAx] neg (inst2 returns i (args p d H a) ≐ zero) :=
  .impI (succ_ne_zero' _ (((returns_at _ _ _ _ _).eqTrans (eqb_of_eq e.wk)).eqSymm.eqTrans .hyp0))

theorem found (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] exB returns (pw p d) (args p d H a) ≐ one := by
  have range : Γ ⊢[PRAAx] Permutation.rangeAll powers (pw p d) (args p d H a) := by
    unfold Permutation.rangeAll
    ipra_enter [] with [h] using [subst_valid,subst_args]
    exact lt_congr (powers_at _ _ _ _ _).eqSymm (.eqRefl _) (power_lt h _ _)
  ipra_obtain ⟨hi,hj,e⟩ := Pigeonhole.pigeonhole range
  have diff := repeat_gap h ha (le_of_lt hi)
    ((powers_at _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (powers_at _ _ _ _ _)))
  have q := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ hi)
  ipra_rw [q] at diff using [subst_power]
  exact ex_intro _ (returns_yes _ _ _ _ _ diff) (le_congr q (.eqRefl _) (le_trans (Common.monus_le_self _ _) hj))

theorem cycle (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] le (order p d H a) (pw p d) ⋏ power p d H a (order p d H a) ≐ one := by
  ipra_obtain ⟨small,hit⟩ := ex_elim _ (found h ha)
  refine .andI small ?_
  ipra_cases (eq_or_ne (power p d H a (order p d H a)) one) as [e,e] with [hit]
  · exact e
  · exact .botE _ (hit.impE ((returns_at _ _ _ _ _).eqTrans (eqb_of_ne e)))

theorem minimal (p d H a i : PTm n) (hi : Γ ⊢[PRAAx] le one i)
    (e : Γ ⊢[PRAAx] power p d H a i ≐ one) : Γ ⊢[PRAAx] le (order p d H a) i := by
  have k := Common.pos_of_one_le hi
  ipra_rw [k] at e using [subst_power]
  ipra_rw [k]
  apply Order.succ_le_succ
  ipra_cases (lt_or_le (pred i) (wit returns (pw p d) (args p d H a))) as [bad,ok] with [e]
  · exact .botE _ ((returns_yes _ _ _ _ _ e).impE (ex_least returns bad))
  · exact ok

#print axioms cycle
#print axioms minimal
#print axioms repeat_gap
#print axioms found

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
