import IPRADerivations.Combinatorics.WeightedTests.MatrixRankAssociativity

/-! # A common translation preserves the relative rank

The difference of i and j is the rank of i⁻¹j. Left translation
of both indices by g or by its inverse preserves this rank even
when the underlying matrices do not commute. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f i j g : PTm n}

theorem move_difference (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    Γ ⊢[PRAAx] move true q p d f (move rev q p d f g i) (move rev q p d f g j) ≐
      move true q p d f i j := by
  cases rev
  · exact (reverse_move hq hp hg hi (move_lt false hq hp hg hj)).eqTrans
      (move_congr true q p d f i (undo_move false hq hp hg hj))
  · refine (reverse_move hq hp hg (move_lt true hq hp hg hi) hj).eqSymm.eqTrans ?_
    have e : Γ ⊢[PRAAx] move false q p d f g (move true q p d f g i) ≐ i :=
      undo_move true hq hp hg hi
    ipra_rw [e] using [subst_move]

theorem permutation_difference (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let u := args q p d f
    let shift := fun x => inst2 (permutation rev) x (pairT g u)
    let diff := fun x y => inst2 (permutation true) y (pairT x u)
    Γ ⊢[PRAAx] diff (shift i) (shift j) ≐ diff i j := by
  dsimp only
  have l := permutation_at (Γ := Γ) rev q p d f g i
  have r := permutation_at (Γ := Γ) rev q p d f g j
  refine (congrInst2 _ r (Common.congrPairT l (.eqRefl _))).eqTrans ?_
  exact (permutation_at _ _ _ _ _ _ _).eqTrans
    ((move_difference rev hq hp hg hi hj).eqTrans (permutation_at _ _ _ _ _ _ _).eqSymm)

#print axioms move_difference
#print axioms permutation_difference

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
