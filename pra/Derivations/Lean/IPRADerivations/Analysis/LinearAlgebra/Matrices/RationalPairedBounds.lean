import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairedTolerance

/-! # From complex peak tolerances to entry bounds

Membership of each real row in a complex pair supplies an in-range
complex index. This also covers an empty sample table. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianEuclideanDistanceName (fraction_represents)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (abs_le_of_square_bound)
open GaussianRationalMetric (bounded subst_bounded)
open RationalArgmin (transitive)
open RationalGaussianEmbedding (embed subst_embed bounded_abs_iff)
open RationalKroneckerProduct (kron_quo_lt)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y W m k i j B T : PTm n}

theorem coordinate_small (ht : Γ ⊢[PRAAx] le one T)
    (eq : Γ ⊢[PRAAx] matEq Y W (m*two) k) (h : Γ ⊢[PRAAx] pairedTolerances Y W m k B T)
    (hi : Γ ⊢[PRAAx] lt i (m*two)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (embed (cell Y i j)) B T := by
  have cap := paired_small eq h (kron_quo_lt hi) hj
  have sq := transitive (maximal Y j hi)
    (coordinate_le_paired Y (peak Y (m*two) j) j)
  apply (bounded_abs_iff _ B ht).iffMpr
  exact abs_le_of_square_bound ht (fraction_represents B T ht)
    (fraction_represents (B*B) (T*T) (Common.one_le_mul _ _ ht ht)) (transitive sq cap)

theorem small_of_paired (ht : Γ ⊢[PRAAx] le one T)
    (eq : Γ ⊢[PRAAx] matEq Y W (m*two) k) (h : Γ ⊢[PRAAx] pairedTolerances Y W m k B T) :
    Γ ⊢[PRAAx] smallEntries Y (m*two) k B T := by
  unfold smallEntries smallRow
  ipra_enter [hi,hj] with [ht,eq,h] using [subst_matEq,subst_pairedTolerances,
    subst_bounded,subst_embed,subst_cell,PTm.subst_mul,InductTactics.subst_two]
  exact coordinate_small ht eq h hi hj

#print axioms coordinate_small
#print axioms small_of_paired

end LeanProofs.IPRA.Analysis.RationalColumnPeak
