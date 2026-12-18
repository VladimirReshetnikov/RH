import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleTransport

/-! # A product of tuple ranks is the identity in either order -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d f g h : PTm n}

theorem cyclic_zero (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (total q d f)) (hh : Γ ⊢[PRAAx] lt h (total q d f))
    (e : Γ ⊢[PRAAx] move false q d f g h ≐ zero) :
    Γ ⊢[PRAAx] move false q d f h g ≐ zero := by
  apply move_cancel hq hg (move_lt false hq hh hg) (total_pos _ _ hq)
  have u := move_units hq hg
  exact (move_assoc hq hg hh hg).eqSymm.eqTrans
    ((move_congr false q _ _ e (.eqRefl _)).eqTrans (u.andE₁.eqTrans u.andE₂.eqSymm))

#print axioms cyclic_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
