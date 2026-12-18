import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleTransport
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDifferenceChain

/-! # Left and right quotients of tuples

The relative tuple of gx and gy is x⁻¹y. The simultaneous right
difference projects to the element carrying x to y by multiplication
on the left. These quotients are conjugate by x. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f g x y : PTm n}

namespace Tuple

theorem relative_left (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hx : Γ ⊢[PRAAx] lt x (total q d f))
    (hy : Γ ⊢[PRAAx] lt y (total q d f)) :
    Γ ⊢[PRAAx] move true q d f (move false q d f g x) (move false q d f g y) ≐
      move true q d f x y := by
  have h := move_lt true hq hx hy
  have step := (move_assoc hq hg hx h).eqTrans
    (move_congr false q d f (.eqRefl g) (undo_move true hq hx hy))
  exact (move_congr true q d f (.eqRefl _) step.eqSymm).eqTrans
    (undo_move false hq (move_lt false hq hg hx) h)

#print axioms relative_left

end Tuple

namespace Simultaneous

theorem factor_difference (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt x (total q p d f)) (hy : Γ ⊢[PRAAx] lt y (total q p d f)) :
    let rank := factorRank side q p d f
    let t := rightDifference x y (args q p d f)
    Γ ⊢[PRAAx] Tuple.move false (factorModulus side q p) d f (rank t) (rank x) ≐ rank y := by
  intro rank t
  have ht := rightDifference_lt hq hp hx hy
  have h := factor_move side true hq hp ht hy
  ipra_rw [rightDifference_read hq hp hx hy] at h using [subst_factorRank]
  have hP : Γ ⊢[PRAAx] le two (factorModulus side q p) := by cases side <;> assumption
  exact (Tuple.move_congr false _ _ _ (.eqRefl _) h).eqTrans
    (Tuple.undo_move true hP (factor_lt side hq hp ht) (factor_lt side hq hp hy))

#print axioms factor_difference

end Simultaneous

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
