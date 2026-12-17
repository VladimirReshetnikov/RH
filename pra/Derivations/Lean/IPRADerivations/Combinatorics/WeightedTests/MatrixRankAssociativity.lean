import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleAssociativity
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodePermutation

/-! # Multiplication and inverse translation on filtered ranks

The index used to read a function translated by gh is obtained
by applying the two inverse translations, first g and then h. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j g h : PTm n}

variable {k : PTm n}

theorem move_assoc (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f))
    (hk : Γ ⊢[PRAAx] lt k (total q p d f)) :
    Γ ⊢[PRAAx] move false q p d f (move false q p d f g h) k ≐
      move false q p d f g (move false q p d f h k) := by
  have l := code_move false hq hp (move_lt false hq hp hg hh) hk
  have r := code_move false hq hp hg (move_lt false hq hp hh hk)
  ipra_rw [code_move false hq hp hg hh] at l using [subst_translate]
  ipra_rw [code_move false hq hp hh hk] at r using [subst_translate]
  have e := l.eqTrans ((product_assoc hq hp (code_valid hg) (code_valid hh) (code_valid hk)).eqTrans r.eqSymm)
  refine (index_code (move_lt false hq hp (move_lt false hq hp hg hh) hk)).eqSymm.eqTrans ?_
  ipra_rw [e] using [subst_index]
  exact index_code (move_lt false hq hp hg (move_lt false hq hp hh hk))

theorem move_congr (rev : Bool) (q p d f g : PTm n) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] move rev q p d f g a ≐ move rev q p d f g b := by
  ipra_rw [e] using [subst_move]

theorem reverse_move (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f))
    (hk : Γ ⊢[PRAAx] lt k (total q p d f)) :
    Γ ⊢[PRAAx] move true q p d f (move false q p d f g h) k ≐
      move true q p d f h (move true q p d f g k) := by
  have x := move_lt true hq hp hg hk
  have y := move_lt true hq hp hh x
  have back := (move_assoc hq hp hg hh y).eqTrans
    ((move_congr false q p d f g (undo_move true hq hp hh x)).eqTrans (undo_move true hq hp hg hk))
  exact (move_congr true _ _ _ _ _ back.eqSymm).eqTrans
    (undo_move false hq hp (move_lt false hq hp hg hh) y)

theorem permutation_compose (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hh : Γ ⊢[PRAAx] lt h (total q p d f))
    (hk : Γ ⊢[PRAAx] lt k (total q p d f)) :
    let u := args q p d f
    let product := inst2 (permutation false) h (pairT g u)
    let read := fun x i => inst2 (permutation true) i (pairT x u)
    Γ ⊢[PRAAx] read product k ≐ read h (read g k) := by
  dsimp only
  have e := permutation_at (Γ := Γ) false q p d f g h
  refine (congrInst2 _ (.eqRefl _) (Common.congrPairT e (.eqRefl _))).eqTrans ?_
  refine (permutation_at _ _ _ _ _ _ _).eqTrans ((reverse_move hq hp hg hh hk).eqTrans ?_)
  exact (permutation_at _ _ _ _ _ _ _).eqSymm.eqTrans
    (congrInst2 _ (permutation_at _ _ _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms move_assoc
#print axioms reverse_move
#print axioms permutation_compose

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
