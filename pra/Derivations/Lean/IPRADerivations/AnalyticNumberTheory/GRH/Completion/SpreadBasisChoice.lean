import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSpan

/-! Extend an independent selection from the first block to a
square basis using only columns from the second. Each column has
an explicit source index in its own block. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose subst_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A B v m s : PTm n)

def frame := chosen (combined A B v m s) v (m+s)
def position (j : PTm n) := index (combined A B v m s) v (m+s) j
def secondary (j : PTm n) := monus (position A B v m s j) m

ipra_subst frame [subst_chosen,subst_combined]
ipra_subst position [subst_index,subst_combined]
ipra_subst secondary [subst_position]

theorem frame_basis (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v) :
    Γ ⊢[PRAAx] shape (frame A B v m s) v v ⋏ rank (frame A B v m s) v v ≐ v :=
  basis _ _ _ (combined_shape A B v m s) v (combined_rank A B v m s h)

theorem primary_column (j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hj : Γ ⊢[PRAAx] lt j (rank A v m)) :
    Γ ⊢[PRAAx] lt (position A B v m s j) m := by
  have k := lt_of_lt_of_le hj (rank_le_rows A v m)
  have pick := lt_congr (.eqRefl j) (combined_rank A B v m s h).eqSymm k
  exact (split_at A v _ m s j (first_block _ _ _ _ _) pick).andE₁.impE hj

theorem primary_at (i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j (rank A v m)) :
    Γ ⊢[PRAAx] cell (frame A B v m s) i j ≐ cell A i (position A B v m s j) := by
  have k := lt_of_lt_of_le hj (rank_le_rows A v m)
  have pick := lt_congr (.eqRefl j) (combined_rank A B v m s h).eqSymm k
  exact (original _ _ _ _ _ hi pick).eqTrans (first_at _ _ _ _ _ _ _ hi
    (primary_column A B v m s j h hj))

theorem secondary_column (j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (lo : Γ ⊢[PRAAx] le (rank A v m) j) (hj : Γ ⊢[PRAAx] lt j v) :
    let x := position A B v m s j
    let u := secondary A B v m s j
    Γ ⊢[PRAAx] x ≐ m+u ⋏ lt u s := by
  intro x u
  have pick := lt_congr (.eqRefl j) (combined_rank A B v m s h).eqSymm hj
  have lower := (split_at A v _ m s j (first_block _ _ _ _ _) pick).andE₂.impE lo
  have e : Γ ⊢[PRAAx] x ≐ m+u := eq_add_of_le lower
  have hi := lt_congr e (.eqRefl _) (pivot_bounds _ _ _ _ pick)
  exact .andI e (by ipra_le sl hi)

theorem secondary_at (i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i v) (lo : Γ ⊢[PRAAx] le (rank A v m) j) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (frame A B v m s) i j ≐ cell B i (secondary A B v m s j) := by
  have pick := lt_congr (.eqRefl j) (combined_rank A B v m s h).eqSymm hj
  have b := secondary_column A B v m s j h lo hj
  refine (original _ _ _ _ _ hi pick).eqTrans ?_
  change Γ ⊢[PRAAx] cell (combined A B v m s) i (position A B v m s j) ≐ _
  ipra_rw [b.andE₁] using [subst_cell]
  exact second_at _ _ _ _ _ _ _ hi b.andE₂

#print axioms frame_basis
#print axioms primary_column
#print axioms primary_at
#print axioms secondary_column
#print axioms secondary_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
