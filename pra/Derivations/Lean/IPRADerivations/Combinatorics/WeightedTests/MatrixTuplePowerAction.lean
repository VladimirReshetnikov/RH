import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePermutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePower

/-! # The tuple action in tensor order

Each digit is a one-place rank. Both translations and their inverses
act on the digits by the corresponding one-place permutations. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {q d f g h i : PTm n}

theorem toPower_lt (hq : Γ ⊢[PRAAx] le two q) (hg : Γ ⊢[PRAAx] lt g (total q d f)) :
    Γ ⊢[PRAAx] lt (inst2 toPower g (args q d f)) (pw (total q d one) f) :=
  lt_congr (toPower_at _ _ _ _).eqSymm (.eqRefl _) (compress_lt hq (code_valid hg))

theorem toPower_digit (hq : Γ ⊢[PRAAx] le two q) (hg : Γ ⊢[PRAAx] lt g (total q d f))
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] digit (total q d one) (inst2 toPower g (args q d f)) i ≐
      index q d one (get q d (code q d f g) i) := by
  ipra_rw [toPower_at] using [subst_digit]
  exact compress_get hq (code_valid hg) hi

theorem single_translate (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] isUnit q d g) (hh : Γ ⊢[PRAAx] isUnit q d h) :
    Γ ⊢[PRAAx] translate rev q d one g h ≐ op rev q d g h := by
  have hlt := (translate_valid rev hq (single_valid hg) (single_valid hh)).andE₁
  have eq := get_single (lt_congr (.eqRefl _) (Common.pw_one _) hlt)
  refine eq.eqSymm.eqTrans ((translate_get rev d g h (le_trans Common.one_le_two hq)
    (show Γ ⊢[PRAAx] lt zero one from le_refl one)).eqTrans ?_)
  cases rev <;> simp only [op,Bool.false_eq_true,if_true,if_false] <;>
    ipra_rw [get_single hg.andE₁,get_single hh.andE₁] using [subst_relative,subst_mul]

theorem move_index (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] isUnit q d g) (hh : Γ ⊢[PRAAx] isUnit q d h) :
    Γ ⊢[PRAAx] move rev q d one (index q d one g) (index q d one h) ≐
      index q d one (op rev q d g h) := by
  unfold move
  ipra_rw [code_index hq (single_valid hg),code_index hq (single_valid hh),
    single_translate rev hq hg hh] using [subst_translate,subst_index]

theorem toPower_move (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hh : Γ ⊢[PRAAx] lt h (total q d f))
    (hi : Γ ⊢[PRAAx] lt i f) :
    let M := total q d one
    let z := args q d f
    Γ ⊢[PRAAx] digit M (inst2 toPower (move rev q d f g h) z) i ≐
      move rev q d one (digit M (inst2 toPower g z) i) (digit M (inst2 toPower h z) i) := by
  dsimp only
  refine (toPower_digit hq (move_lt rev hq hg hh) hi).eqTrans ?_
  ipra_rw [code_move rev hq hg hh,translate_get rev _ _ _ (le_trans Common.one_le_two hq) hi,
    toPower_digit hq hg hi,toPower_digit hq hh hi] using [subst_index,subst_get,subst_move]
  exact (move_index rev hq (get_unit (code_valid hg) hi) (get_unit (code_valid hh) hi)).eqSymm

#print axioms toPower_lt
#print axioms toPower_move

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
