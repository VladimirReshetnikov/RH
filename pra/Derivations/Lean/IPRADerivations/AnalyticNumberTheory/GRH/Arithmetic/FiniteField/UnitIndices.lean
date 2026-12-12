import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Translation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-! Index nonzero polynomial words by their predecessors.
Right multiplication by any nonzero element gives a bounded
permutation with an explicit inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (p d : PTm n) := monus (pw p d) one
def act (p d H a i : PTm n) := pred (mul p d H (succ i) a)

ipra_subst size
ipra_subst act [subst_mul]

variable {p d H a b i : PTm n}

theorem cardinality (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] pw p d ≐ one+size p d :=
  eq_add_of_le (le_of_lt (identity h).andE₁)

theorem from_index (h : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i (size p d)) :
    Γ ⊢[PRAAx] member p d (succ i) :=
  .andI (by ipra_le! with [cardinality h,hi]) (.impI (succ_ne_zero' _ .hyp0))

theorem action_bound (h : Γ ⊢[PRAAx] valid p d H) (a i : PTm n) :
    Γ ⊢[PRAAx] lt (act p d H a i) (size p d) := by
  have pos : Γ ⊢[PRAAx] le one (size p d) := Common.one_le_monus_of_lt _ _ (identity h).andE₁
  unfold act
  have k := bound h (succ i) a
  have e := cardinality h
  ipra_cases (zero_or_succ (mul p d H (succ i) a)) as [z,s] with [pos,k,e]
  · ipra_rw [z,pred_zero]
    exact pos
  · ipra_le! with [s,k,e]

theorem read_action (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hi : Γ ⊢[PRAAx] lt i (size p d)) :
    Γ ⊢[PRAAx] succ (act p d H a i) ≐ mul p d H (succ i) a :=
  (Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero
    (closed h (from_index h hi) ha).andE₂)).eqSymm

theorem act_act (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hb : Γ ⊢[PRAAx] member p d b) (e : Γ ⊢[PRAAx] mul p d H a b ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (size p d)) :
    Γ ⊢[PRAAx] act p d H b (act p d H a i) ≐ i := by
  have hx := (from_index h hi).andE₁
  have r := read_action h hb (action_bound h a i)
  ipra_rw [read_action h ha hi,assoc h hx ha.andE₁ hb.andE₁,e,right_one h hx] at r using [subst_mul]
  exact succ_inj r

def forward : PTm 2 :=
  let z := var 1
  act (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) (var 0)

def backward : PTm 2 :=
  let z := var 1
  let p := fstT z
  let d := fstT (sndT z)
  let H := fstT (sndT (sndT z))
  let a := sndT (sndT (sndT z))
  act p d H (back p d H a) (var 0)

theorem forward_at (p d H a i : PTm n) :
    Γ ⊢[PRAAx] inst2 forward i (args p d H a) ≐ act p d H a i := by
  unfold args
  ipra_eval [forward,subst_act]

theorem backward_at (p d H a i : PTm n) :
    Γ ⊢[PRAAx] inst2 backward i (args p d H a) ≐ act p d H (back p d H a) i := by
  unfold args
  ipra_eval [backward,subst_act,subst_back]

#print axioms action_bound
#print axioms read_action
#print axioms act_act
#print axioms forward_at
#print axioms backward_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
