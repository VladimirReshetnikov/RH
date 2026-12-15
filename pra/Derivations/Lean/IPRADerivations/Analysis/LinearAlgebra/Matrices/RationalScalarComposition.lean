import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeCompletionElimination
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner

/-! Scalar diagonals commute with every square right map, with no
shape or canonical-entry assumption on the original table. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.RationalScalarComposition

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup diagonal_dot weight_upper)
open GaussianVandermondeCompletionElimination (delta_symm)
open RationalSquareComposition (same sameRow mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem entry (d m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diagonal d m m) i j ≐ qmul (delta i j) d :=
  (diagonal_lookup _ _ _ _ _ hi hj).eqTrans (qmul_congr (.eqRefl _) (weight_upper _ _ _ hi))

theorem left (d A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (diagonal d m m) A m) i j ≐ qmul d (cell A i j) :=
  (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((diagonal_dot _ _ _ _ _ _ hi).eqTrans
    (qmul_congr (weight_upper _ _ _ hi) (.eqRefl _)))

private theorem swap (d m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diagonal d m m) i j ≐ cell (diagonal d m m) j i :=
  (entry _ _ _ _ hi hj).eqTrans ((qmul_congr (delta_symm _ _) (.eqRefl _)).eqTrans
    (entry _ _ _ _ hj hi).eqSymm)

theorem right (A d m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul A (diagonal d m m) m) i j ≐ qmul d (cell A i j) := by
  have h : Γ ⊢[PRAAx] scalarDot A (diagonal d m m) m i j ≐
      scalarDot (diagonal d m m) (transpose A m m) m j i := by
    unfold scalarDot
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [hk] with [hi,hj]
    exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans
      ((qmul_congr (swap _ _ _ _ hk hj) (transpose_lookup _ _ _ _ _ hk hi).eqSymm).eqTrans
        (scalar_body_at _ _ _ _ _).eqSymm))
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (h.eqTrans
    ((diagonal_dot _ _ _ _ _ _ hj).eqTrans (qmul_congr (weight_upper _ _ _ hj)
      (transpose_lookup _ _ _ _ _ hj hi))))

theorem commute (d A m : PTm n) :
    Γ ⊢[PRAAx] same (mul (diagonal d m m) A m) (mul A (diagonal d m m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj]
  exact (left _ _ _ _ _ hi hj).eqTrans (right _ _ _ _ _ hi hj).eqSymm

private theorem combine_cell (x y z m i j : PTm n) (h : Γ ⊢[PRAAx] qmul x y ≐ z)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (diagonal x m m) (diagonal y m m) m) i j ≐ cell (diagonal z m m) i j :=
  (right _ _ _ _ _ hi hj).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr (entry _ _ _ _ hi hj) (.eqRefl _)).eqTrans ((qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) h).eqTrans (entry _ _ _ _ hi hj).eqSymm))))

theorem combine (x y z m : PTm n) (h : Γ ⊢[PRAAx] qmul x y ≐ z) :
    Γ ⊢[PRAAx] same (mul (diagonal x m m) (diagonal y m m) m) (diagonal z m m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h]
  exact combine_cell _ _ _ _ _ _ h hi hj

#print axioms commute
#print axioms combine

end LeanProofs.IPRA.Analysis.RationalScalarComposition
