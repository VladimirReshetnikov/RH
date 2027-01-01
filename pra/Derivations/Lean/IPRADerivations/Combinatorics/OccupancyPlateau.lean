import IPRADerivations.Combinatorics.OccupancyTranspose

/-! # Heights between two successive row lengths

For decreasing row lengths the slots from row h up to but excluding
row h-1 have height exactly h. Equal successive lengths give an empty
interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_one_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x i c : PTm n}

theorem transpose_between (d : Γ ⊢[PRAAx] decreasing f N x) (hi : Γ ⊢[PRAAx] lt (succ i) N)
    (lo : Γ ⊢[PRAAx] le (inst2 f (succ i) x) c) (top : Γ ⊢[PRAAx] lt c (inst2 f i x)) :
    Γ ⊢[PRAAx] inst2 (transpose f) c (pairT N x) ≐ succ i := by
  let h := inst2 (transpose f) c (pairT N x)
  have lower : Γ ⊢[PRAAx] lt i h := (lt_bit_one_iff _ _).iffMp
    ((transpose_bit c d (le_of_lt hi)).eqTrans ((lt_bit_one_iff _ _).iffMpr top))
  refine le_antisymm ?_ lower
  ipra_cases lt_or_le (succ i) h as [high,ok] with [lo,d,hi]
  · exact le_lt_absurd _ lo ((lt_bit_one_iff _ _).iffMp
      ((transpose_bit c d hi).eqSymm.eqTrans ((lt_bit_one_iff _ _).iffMpr high)))
  · exact ok

#print axioms transpose_between

end LeanProofs.IPRA.Combinatorics.Occupancy
