import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianLeftRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianProduct
import IPRADerivations.Foundations.FiniteSetCoproducts

/-! # Completing a rectangular basis with separate unit columns

Place a rational X by r matrix at the top left of an (X + v) by v table.
The j-th auxiliary column for r ≤ j < v has a single one at row X + j.
An explicit block left inverse transfers full column rank, including to
Gaussian rational tables whose entries agree with the embedding. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPaddedBasis

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open LeanProofs.IPRA.Foundations.FiniteSetCoproducts (monus_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram (rank_of_left)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open RationalBlockMatrices
open RationalBlockTriangular
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne subst_embed)
open RationalGaussianProduct (embeds embedRow embedded_right_inverse)
open RationalMatrixAlgebra
open RationalFullRankSolver
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_recode add_zero_left add_zero_right)
open RationalAlgebra (add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B X r v i j : PTm n}

private def tailBody : PTm 3 :=
  condVal (isLt (var 1) (var 2)) scalarZero
    (condVal (isEq (var 0) (var 1)) scalarOne scalarZero)

private def units (r v : PTm n) := table tailBody v v r

ipra_subst units [subst_table]

def completed (B X r v : PTm n) :=
  vcatMat (hcatMat B (zeroMat X (monus v r)) X r (monus v r)) (units r v) X v v

ipra_subst completed [subst_vcatMat, subst_hcatMat, subst_zeroMat, subst_units]

private theorem units_at (r : PTm n) (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (units r v) i j ≐ condVal (isLt j r) scalarZero
      (condVal (isEq i j) scalarOne scalarZero) := by
  refine (table_lookup tailBody v v r i j hi hj).eqTrans ?_
  ipra_eval [tailBody, subst_condVal, subst_isLt, subst_isEq, subst_scalarZero, subst_scalarOne]

theorem top (B v : PTm n) (hi : Γ ⊢[PRAAx] lt i X) (hj : Γ ⊢[PRAAx] lt j r)
    (hr : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] cell (completed B X r v) i j ≐ cell B i j :=
  (vcatMat_top _ _ _ _ _ _ _ hi (lt_of_lt_of_le hj hr)).eqTrans
    (hcatMat_left _ _ _ _ _ _ _ hi hj)

private theorem lower (B X r : PTm n) (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (completed B X r v) (X+i) j ≐ cell (units r v) i j := by
  refine (vcatMat_bot _ _ _ _ _ _ _ (le_add_right X i) (add_lt_left X hi) hj).eqTrans ?_
  ipra_rw [add_monus' i X] using [subst_cell]

theorem bottom (B X : PTm n) (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j r)
    (hr : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] cell (completed B X r v) (X+i) j ≐ scalarZero := by
  have hjv := lt_of_lt_of_le hj hr
  exact (lower B X r hi hjv).eqTrans ((units_at r hi hjv).eqTrans (condVal_one (isLt_of_lt hj)))

theorem bottom_auxiliary (B X : PTm n) (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j v)
    (h : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (completed B X r v) (X+i) j ≐ condVal (isEq i j) scalarOne scalarZero :=
  (lower B X r hi hj).eqTrans ((units_at r hi hj).eqTrans (condVal_zero (isLt_of_le h)))

private theorem right_zero (B : PTm n) (hi : Γ ⊢[PRAAx] lt i X)
    (hj : Γ ⊢[PRAAx] lt j (r+v)) (h : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (hcatMat B (zeroMat X v) X r v) i j ≐ scalarZero :=
  (hcatMat_right _ _ _ _ _ _ _ hi h hj).eqTrans (zeroMat_at _ _ _ _ hi (monus_lt h hj))

theorem top_auxiliary (B : PTm n) (hi : Γ ⊢[PRAAx] lt i X) (hj : Γ ⊢[PRAAx] lt j v)
    (h : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (completed B X r v) i j ≐ scalarZero :=
  (vcatMat_top _ _ _ _ _ _ _ hi hj).eqTrans (right_zero B hi
    (lt_congr (.eqRefl _) (eq_add_of_le (le_trans h (le_of_lt hj))) hj) h)

theorem auxiliary (B : PTm n) (hi : Γ ⊢[PRAAx] lt i (X+v)) (hj : Γ ⊢[PRAAx] lt j v)
    (h : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (completed B X r v) i j ≐ condVal (isEq i (X+j)) scalarOne scalarZero := by
  ipra_cases lt_or_le i X as [up,dn] with [hi,hj,h]
  · exact (top_auxiliary B up hj h).eqTrans
      (condVal_zero (isEq_of_ne (Common.ne_of_lt (lt_of_lt_of_le up (le_add_right X j))))).eqSymm
  have hn := monus_lt dn hi
  have e := eq_add_of_le dn
  ipra_rw [e] using [subst_cell, subst_condVal, subst_isEq]
  refine (bottom_auxiliary B X hn hj h).eqTrans ?_
  ipra_cases eq_or_ne (monus i X) j as [eq,ne]
  · exact (condVal_one (isEq_of_eq eq)).eqTrans
      (condVal_one (isEq_of_eq (congrAdd (.eqRefl _) eq))).eqSymm
  · refine (condVal_zero (isEq_of_ne ne)).eqTrans (condVal_zero (isEq_of_ne ?_)).eqSymm
    ipra_enter [eq] with [ne]
    exact ne.impE (add_left_cancel eq)

private def firstUnits (r b : PTm n) :=
  vcatMat (hcatMat (identityMat r) (zeroMat r b) r r b) (zeroMat b (r+b)) r b (r+b)

ipra_subst firstUnits [subst_vcatMat, subst_hcatMat, subst_identityMat, subst_zeroMat]

private theorem first_early {b : PTm n} (hi : Γ ⊢[PRAAx] lt i (r+b))
    (hj : Γ ⊢[PRAAx] lt j (r+b)) (e : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (firstUnits r b) i j ≐ cell (identityMat (r+b)) i j := by
  ipra_cases lt_or_le i r as [up,dn] with [hi,hj,e]
  · refine (vcatMat_top _ _ _ _ _ _ _ up hj).eqTrans ((hcatMat_left _ _ _ _ _ _ _ up e).eqTrans ?_)
    exact (identityMat_at _ _ _ up e).eqTrans (identityMat_at _ _ _ hi hj).eqSymm
  · refine (vcatMat_bot _ _ _ _ _ _ _ dn hi hj).eqTrans
      ((zeroMat_at _ _ _ _ (monus_lt dn hi) hj).eqTrans (identityMat_off _ _ _ hi hj ?_).eqSymm)
    ipra_enter [eq] with [e,dn]
    exact (Common.ne_of_lt (lt_of_lt_of_le e dn)).impE eq.eqSymm

private theorem first_late {b : PTm n} (hi : Γ ⊢[PRAAx] lt i (r+b))
    (hj : Γ ⊢[PRAAx] lt j (r+b)) (e : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (firstUnits r b) i j ≐ scalarZero := by
  ipra_cases lt_or_le i r as [up,dn] with [hi,hj,e]
  · exact (vcatMat_top _ _ _ _ _ _ _ up hj).eqTrans (right_zero _ up hj e)
  · exact (vcatMat_bot _ _ _ _ _ _ _ dn hi hj).eqTrans (zeroMat_at _ _ _ _ (monus_lt dn hi) hj)

private theorem split_cell {b : PTm n} (hi : Γ ⊢[PRAAx] lt i (r+b))
    (hj : Γ ⊢[PRAAx] lt j (r+b)) :
    Γ ⊢[PRAAx] rationalEq (cell (matAdd (firstUnits r b) (units r (r+b)) (r+b) (r+b)) i j)
      (cell (identityMat (r+b)) i j) := by
  refine rationalEq_trans (rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_))
    (rationalEq_recode _)
  ipra_cases lt_or_le j r as [e,l] with [hi,hj]
  · exact (add_congr (first_early hi hj e)
      ((units_at r hi hj).eqTrans (condVal_one (isLt_of_lt e)))).eqTrans (add_zero_right _)
  · exact (add_congr (first_late hi hj l)
      ((units_at r hi hj).eqTrans ((condVal_zero (isLt_of_le l)).eqTrans
        (identityMat_at _ _ _ hi hj).eqSymm))).eqTrans (add_zero_left _)

private theorem split_units (r b : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (firstUnits r b) (units r (r+b)) (r+b) (r+b))
      (identityMat (r+b)) (r+b) (r+b) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq, subst_cell, subst_matAdd, subst_firstUnits,
    subst_units, subst_identityMat]
  exact split_cell hi hj

/-- Pad the original left inverse by zero rows, and read out the auxiliary
columns with the identity on the lower block. -/
private theorem full_sum (b : PTm n) (h : Γ ⊢[PRAAx] fullColumns B X r) :
    Γ ⊢[PRAAx] fullColumns
      (vcatMat (hcatMat B (zeroMat X b) X r b) (units r (r+b)) X (r+b) (r+b))
      (X+(r+b)) (r+b) := by
  let A := leftInverse B X r
  let V := hcatMat B (zeroMat X b) X r b
  let U := vcatMat A (zeroMat b X) r b X
  have topBlock := matEq_trans (RationalLocalLattice.matMul_hcat_right A B (zeroMat X b) r X r b)
    (matEq_hcatMat (left_inverse B X r h) (matMul_zero_right r X b A))
  have first := matEq_trans (matMul_vcat_left A (zeroMat b X) V r b X (r+b))
    (matEq_vcatMat topBlock (matMul_zero_left b X (r+b) V))
  exact full_of_left_inverse (matEq_trans (matMul_hcat_vcat U (identityMat (r+b)) V
    (units r (r+b)) (r+b) X (r+b) (r+b)) (matEq_trans
      (matAdd_congr_matEq first (matMul_id_left _ _ _)) (split_units r b)))

theorem full (hr : Γ ⊢[PRAAx] le r v) (h : Γ ⊢[PRAAx] fullColumns B X r) :
    Γ ⊢[PRAAx] fullColumns (completed B X r v) (X+v) v := by
  ipra_rw [eq_add_of_le hr] using [subst_fullColumns, subst_completed]
  unfold completed
  ipra_rw [add_monus' (monus v r) r] using [subst_fullColumns, subst_vcatMat,
    subst_hcatMat, subst_zeroMat]
  exact full_sum _ h

/-- The Gaussian matrix code need only agree with the embedding on its rectangle. -/
theorem gaussian_rank_of_embeds {A : PTm n} (h : Γ ⊢[PRAAx] fullColumns B X r)
    (s : Γ ⊢[PRAAx] shape A X r) (e : Γ ⊢[PRAAx] embeds B A X r) :
    Γ ⊢[PRAAx] rank A X r ≐ r := by
  let R := leftInverse B X r
  have f : Γ ⊢[PRAAx] embeds R (matrix R r X) r X := by
    unfold embeds embedRow
    ipra_enter [hi,hj] using [subst_embed, subst_cell, subst_matrix]
    exact (matrix_lookup _ _ _ _ _ hi hj).eqSymm
  exact rank_of_left _ _ _ _ s (embedded_right_inverse f e (left_inverse _ _ _ h))

theorem gaussian_rank {A : PTm n} (hr : Γ ⊢[PRAAx] le r v)
    (h : Γ ⊢[PRAAx] fullColumns B X r) (s : Γ ⊢[PRAAx] shape A (X+v) v)
    (e : Γ ⊢[PRAAx] embeds (completed B X r v) A (X+v) v) :
    Γ ⊢[PRAAx] rank A (X+v) v ≐ v :=
  gaussian_rank_of_embeds (full hr h) s e

#print axioms full
#print axioms gaussian_rank

end LeanProofs.IPRA.Analysis.RationalPaddedBasis
