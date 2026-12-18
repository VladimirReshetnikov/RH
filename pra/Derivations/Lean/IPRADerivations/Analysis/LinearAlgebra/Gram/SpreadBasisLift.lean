import IPRADerivations.Analysis.LinearAlgebra.Matrices.ColumnDictionary
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisChoice

/-! Use the pivot history of the target space to select columns
in a larger space. The lifted and projected families share both
indices and the split point. -/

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
open GaussianRationalPivotColumnRestriction (retainedCount retained_count restrictColumns
  subst_restrictColumns restricted_shape restricted_lookup)
open GaussianRationalRankNullityCriterion (finalHistory subst_finalHistory)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A B X Z R v m s : PTm n)

def lifted :=
  restrictColumns (combined X Z R m s) R (m+s) (finalHistory (combined A B v m s) v (m+s))

ipra_subst lifted [subst_restrictColumns,subst_combined,subst_finalHistory]

private theorem width_shape (T R N H k : PTm n)
    (e : Γ ⊢[PRAAx] retainedCount H N ≐ k) :
    Γ ⊢[PRAAx] shape (restrictColumns T R N H) R k := by
  ipra_rw [e.eqSymm] using [GaussianRationalRowElimination.subst_shape]
  exact restricted_shape _ _ _ _

theorem lifted_shape (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v) :
    Γ ⊢[PRAAx] shape (lifted A B X Z R v m s) R v :=
  width_shape _ _ _ _ _ ((retained_count _ _).eqTrans (combined_rank A B v m s h))

theorem lifted_at (i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (lifted A B X Z R v m s) i j ≐
      cell (combined X Z R m s) i (position A B v m s j) :=
  restricted_lookup _ _ _ _ _ _ hi (lt_congr (.eqRefl _)
    ((retained_count _ _).eqTrans (combined_rank A B v m s h)).eqSymm hj)

theorem lifted_primary (i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j (rank A v m)) :
    Γ ⊢[PRAAx] cell (lifted A B X Z R v m s) i j ≐ cell X i (position A B v m s j) :=
  (lifted_at A B X Z R v m s i j h hi (lt_of_lt_of_le hj (rank_le_rows _ _ _))).eqTrans
    (first_at _ _ _ _ _ _ _ hi (primary_column _ _ _ _ _ _ h hj))

theorem lifted_secondary (i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i R) (lo : Γ ⊢[PRAAx] le (rank A v m) j) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (lifted A B X Z R v m s) i j ≐ cell Z i (secondary A B v m s j) := by
  have b := secondary_column A B v m s j h lo hj
  refine (lifted_at A B X Z R v m s i j h hi hj).eqTrans ?_
  ipra_rw [b.andE₁] using [subst_cell]
  exact second_at _ _ _ _ _ _ _ hi b.andE₂

theorem lifted_suffix (r : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m) :
    Γ ⊢[PRAAx] ColumnDictionary.suffix (lifted A B X Z R v m s) Z R v r s := by
  unfold ColumnDictionary.suffix
  ipra_enter [hj,late] with [h,e] using [ColumnDictionary.subst_member,subst_lifted,subst_rank,subst_transpose]
  ipra_scope j sh Δ shifting [A,B,v,m,s]
  have lo := le_congr e (.eqRefl _) late
  refine ColumnDictionary.member_of_column (secondary_column A' B' v' m' s' j h lo hj).andE₂ ?_
  unfold ColumnDictionary.equalColumn
  ipra_enter [hi] with [hj,lo,h] using [subst_cell,subst_lifted,subst_rank,subst_transpose,subst_secondary]
  exact lifted_secondary _ _ _ _ _ _ _ _ _ _ h hi lo hj

#print axioms lifted_suffix
#print axioms lifted_shape
#print axioms lifted_at
#print axioms lifted_primary
#print axioms lifted_secondary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
