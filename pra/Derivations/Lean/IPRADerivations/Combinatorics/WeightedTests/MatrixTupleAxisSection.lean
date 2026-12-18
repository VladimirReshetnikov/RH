import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleAxes

/-! # The single-factor section on simultaneous tuple ranks -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i : PTm n}

theorem axis_factors (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (factorModulus side q p) d f)) :
    let g := axisRank side q p d f i
    Γ ⊢[PRAAx] (factorRank side q p d f g ≐ i) ⋏ (factorRank (!side) q p d f g ≐ zero) := by
  cases side
  · exact ranks_pair hq hp hi (Tuple.total_pos d f hp)
  have r := ranks_pair hq hp (Tuple.total_pos d f hq) hi
  exact .andI r.andE₂ r.andE₁

theorem axis_restore (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (hz : Γ ⊢[PRAAx] factorRank (!side) q p d f i ≐ zero) :
    Γ ⊢[PRAAx] axisRank side q p d f (factorRank side q p d f i) ≐ i := by
  cases side
  · exact (pairRank_congr q p d f (.eqRefl _) hz.eqSymm).eqTrans (pair_ranks hq hp hi)
  exact (pairRank_congr q p d f hz.eqSymm (.eqRefl _)).eqTrans (pair_ranks hq hp hi)

#print axioms axis_factors
#print axioms axis_restore

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
