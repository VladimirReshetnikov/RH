import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-! # Coordinate inclusion for Gaussian rational column vectors

The first k rows form the identity when k ≤ b. The pivot count
is therefore k, including for the empty family. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalFiberVandermonde (table subst_table table_length table_row_length table_lookup
  delta subst_delta delta_canonical)
open GaussianRationalRowElimination (shape)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr subst_recode)
open GaussianRationalRightInverseRank (identityCells identityRow)
open GaussianRationalRankNullityCriterion (rank)
open GaussianScalarIdentityDeterminant (identityBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem GaussianRationalFiberVandermonde.table_shape (f : PTm 3) (b k x : PTm n) :
    Γ ⊢[PRAAx] shape (table f b k x) b k := by
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hi] using [subst_table]
  exact table_row_length _ _ _ _ _ hi

namespace GaussianRectangularIdentity

def inclusion (b k : PTm n) := table identityBody b k zero
ipra_subst inclusion [subst_table]

theorem lookup {b k i j : PTm n} (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (inclusion b k) i j ≐ delta i j := by
  simpa [inclusion,identityBody] using table_lookup identityBody b k zero i j hi hj

theorem identity_block {b k : PTm n} (h : Γ ⊢[PRAAx] le k b) :
    Γ ⊢[PRAAx] identityCells (inclusion b k) k := by
  unfold identityCells identityRow
  ipra_enter [hi,hj] with [h] using [subst_recode,subst_cell,subst_inclusion,subst_delta]
  exact (recode_congr (lookup (lt_of_lt_of_le hi h) hj)).eqTrans (recode_eq _ (delta_canonical _ _))

theorem full {b k : PTm n} (h : Γ ⊢[PRAAx] le k b) :
    Γ ⊢[PRAAx] rank (inclusion b k) b k ≐ k :=
  GaussianRationalTransposeRank.identity_prefix_rank _ _ _
    (GaussianRationalFiberVandermonde.table_shape _ _ _ _) h (identity_block h)

#print axioms GaussianRationalFiberVandermonde.table_shape
#print axioms lookup
#print axioms identity_block
#print axioms full

end GaussianRectangularIdentity
end LeanProofs.IPRA.Analysis
