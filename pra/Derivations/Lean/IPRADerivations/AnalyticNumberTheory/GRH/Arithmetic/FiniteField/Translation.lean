import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Coset

/-! Multiplication by a group element preserves the least
word of its coset. The distance from x to this word and
one more than the distance from xa yield the same power. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def back (p d H a : PTm n) := power p d H a (pred (order p d H a))
ipra_subst back [subst_power]

variable {p d H a x : PTm n}

theorem back_mem (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] member p d (back p d H a) := power_mem h ha _

theorem back_mul (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] mul p d H (back p d H a) a ≐ one := by
  have u := (cycle h ha).andE₂
  have r := Common.pos_of_one_le (order_pos (Γ := Γ) p d H a)
  exact (advance _ _ _ _ _).eqSymm.eqTrans
    ((by ipra_rw [r.eqSymm] using [subst_power] : Γ ⊢[PRAAx]
      power p d H a (succ (pred (order p d H a))) ≐ power p d H a (order p d H a)).eqTrans u)

theorem undo (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] mul p d H (mul p d H x a) (back p d H a) ≐ x := by
  refine (assoc h hx ha.andE₁ (back_mem h ha).andE₁).eqTrans ?_
  ipra_rw [(comm h a _).eqTrans (back_mul h ha)] using [subst_mul]
  exact right_one h hx

theorem least_step (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (i : PTm n) :
    Γ ⊢[PRAAx] le (least p d H a x) (least p d H a (walk p d H a x i)) := by
  let j := distance p d H a (walk p d H a x i)
  have l := least_le h ha x (i+j)
  unfold walk at l
  ipra_rw [power_add h ha.andE₁,(assoc h hx (power_lt h _ _) (power_lt h _ _)).eqSymm]
    at l using [subst_mul]
  exact le_congr (.eqRefl _) (arrive h a (walk p d H a x i)) l

theorem same_coset (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] least p d H a x ≐ least p d H a (mul p d H x a) := by
  have f := least_step h ha hx one
  unfold walk at f
  ipra_rw [at_one h ha.andE₁] at f using [subst_mul,subst_least]
  have g := least_step h ha (bound h x a) (pred (order p d H a))
  change Γ ⊢[PRAAx] le (least p d H a (mul p d H x a))
    (least p d H a (mul p d H (mul p d H x a) (back p d H a))) at g
  ipra_rw [undo h ha hx] at g using [subst_least]
  exact le_antisymm f g

theorem step_distance (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hx : Γ ⊢[PRAAx] member p d x) :
    let y := mul p d H x a
    Γ ⊢[PRAAx] power p d H a (distance p d H a x) ≐ power p d H a (succ (distance p d H a y)) := by
  intro y
  let j := distance p d H a y
  refine cancel h hx (power_lt h _ _) (power_lt h _ _) ?_
  refine (arrive h a x).eqTrans ((same_coset h ha hx.andE₁).eqTrans ((arrive h a y).eqSymm.eqTrans ?_))
  refine (assoc h hx.andE₁ ha.andE₁ (power_lt h a j)).eqTrans ?_
  ipra_rw [advance,comm h a (power p d H a j)] using [subst_mul]

#print axioms back_mul
#print axioms undo
#print axioms same_coset
#print axioms step_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
