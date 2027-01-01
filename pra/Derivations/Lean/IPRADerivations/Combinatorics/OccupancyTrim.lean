import IPRADerivations.Combinatorics.OccupancyTranspose

/-! # Counting the boxes below a cut

Deleting p boxes from each column leaves at most the mass of the
rows with index at least p. This estimate also works for an unsorted
list of row lengths and for a rectangle narrower than the rows. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (subst_ltBit)
open private rows_le bit_at from IPRADerivations.Combinatorics.OccupancyTranspose

variable {n : ℕ} {Γ : List (Fm PTm n)} {N H p x y : PTm n} {f g : PTm 2}

def suffixRows (f g : PTm 2) (p H x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    inst2 f (Syn.shift p + var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))

ipra_subst suffixRows [subst_inst2]

theorem trimmed_transpose_le (c : PTm n) (hN : Γ ⊢[PRAAx] le N (p+H))
    (rows : Γ ⊢[PRAAx] suffixRows f g p H x y) :
    Γ ⊢[PRAAx] le (monus (inst2 (transpose f) c (pairT N x)) p)
      (inst2 (transpose g) c (pairT H y)) := by
  unfold transpose
  ipra_rw [oB_at,oB_at]
  apply Order.monus_le_of_le_add
  refine le_trans (prefix_le _ _ hN) (le_congr (sum_split _ _ _ _).eqSymm (.eqRefl _)
    (add_le_add₂ (rows_le _ _ _ _) ?_))
  refine sum_le_params _ _ _ _ _ ?_
  unfold suffixRows at rows
  ipra_enter [hi]
  ipra_rw [inst2_offB_pair,bit_at,bit_at,rows.allOpen.wk.impE hi] using [subst_ltBit]
  exact le_refl _

theorem transpose_total_le (f : PTm 2) (W N x : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF (transpose f)) W (pairT N x)) (ap2 (sumF f) N x) := by
  unfold transpose
  refine le_congr (fubini _ _ _ _).eqSymm (.eqRefl _) (sum_le_params _ _ _ _ _ ?_)
  ipra_enter [_hi]
  ipra_scope j sh Δ shifting [W,x]
  ipra_cases lt_or_le W' (inst2 f j x') as [short,full]
  · exact le_congr (initial_prefix (le_of_lt short)).eqSymm (.eqRefl _) (le_of_lt short)
  · exact le_congr (initial_column full).eqSymm (.eqRefl _) (le_refl _)

#print axioms subst_suffixRows
#print axioms trimmed_transpose_le
#print axioms transpose_total_le

end LeanProofs.IPRA.Combinatorics.Occupancy
