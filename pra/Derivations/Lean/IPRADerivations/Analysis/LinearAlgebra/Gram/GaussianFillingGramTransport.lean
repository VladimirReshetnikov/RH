import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianValueRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramChange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt

/-!
# Pull the filling Gram matrix back to the marked coordinates

Compute the weighted Gram matrix on the original filling rows. Its
pullback along the marked input coordinates equals the actual Gram
matrix of the resulting value rows at each cell.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramTransport

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap)
open LeanProofs.IPRA.Analysis.GaussianRightMapCode (right_map_congr)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)
export LeanProofs.IPRA.Analysis.GaussianRightMapCode (right_map_compose)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point subst_point)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramChange (weighted_gram_right_map)
open TerminalFillingValueRows (valueRows)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def adjointBody : PTm 3 := point (cell (var 2) (var 1) (var 0))

/-- The actual Gaussian conjugate transpose of the coded coordinate table. -/
def adjoint (X N k : PTm n) : PTm n := table adjointBody k N X

ipra_subst adjoint [subst_table]

private theorem adjoint_at (X N k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (adjoint X N k) i j ≐ point (cell X j i) := by
  simpa only [adjoint, adjointBody, subst_point, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    table_lookup adjointBody k N X i j hi hj

private theorem adjoint_eq (X N k : PTm n) :
    Γ ⊢[PRAAx] TerminalRowGramChange.adjoint X N k ≐ adjoint X N k := by
  ipra_table_ext [hi,hj] using [TerminalRowGramChange.subst_adjoint, subst_adjoint]
  exact (TerminalRowGramChange.adjoint_at _ _ _ _ _ hi hj).eqTrans (adjoint_at _ _ _ _ _ hi hj).eqSymm

/-- Pull back the Gram of the filling map along the original marked coordinate table. -/
def coordinateGram (w : PTm 2) (F X b N k x : PTm n) : PTm n :=
  rightMap (rightMap (adjoint X N k) (weightedGram w F b N x) k N N) X k N k

ipra_subst coordinateGram [subst_rightMap, subst_adjoint, subst_weightedGram]

/-- Pullback along a coordinate table gives the entire weighted Gram code. -/
theorem value_gram (w : PTm 2) (F X b N k x : PTm n) :
    Γ ⊢[PRAAx] weightedGram w (valueRows F X b N k) b k x ≐ coordinateGram w F X b N k x := by
  let G := weightedGram w F b N x
  exact (weighted_gram_right_map w F X b N k x).eqTrans
    ((right_map_congr k N k (adjoint_eq X N k) (.eqRefl _)).eqTrans
      (right_map_compose (adjoint X N k) G X k N N k).eqSymm)

/-- The actual value-row Gram cells agree with the pullback of the Gram of the filling matrix. -/
@[deprecated_arg hi _hi (since := "2026-12-21"), deprecated_arg hj _hj (since := "2026-12-21")]
theorem value_gram_at (w : PTm 2) (F X b N k x i j : PTm n)
    (_hi : Γ ⊢[PRAAx] lt i k) (_hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (valueRows F X b N k) b k x) i j ≐
      cell (coordinateGram w F X b N k x) i j :=
  cell_congr (value_gram w F X b N k x) (.eqRefl _) (.eqRefl _)

/-- The pullback and the original value-row Gram determinant are the same literal Gaussian value. -/
theorem value_gram_det (w : PTm 2) (F X b N k x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w (valueRows F X b N k) b k x) k ≐
      scalarDet (coordinateGram w F X b N k x) k := by
  ipra_congr (scalarDet (var 0) (var 1) : PTm 2)
    with [value_gram w F X b N k x, .eqRefl k] using [subst_scalarDet]

/-- Restricting the actual value rows gives the Gram determinant of the corresponding marked coordinates. -/
theorem restricted_value_gram_det (w : PTm 2) (F X T b N V k x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w (rightMap (valueRows F X b N V) T b V k) b k x) k ≐
      scalarDet (coordinateGram w F (rightMap X T N V k) b N k x) k := by
  let X₀ := rightMap X T N V k
  have same : Γ ⊢[PRAAx] rightMap (valueRows F X b N V) T b V k ≐ valueRows F X₀ b N k :=
    right_map_compose F X T b N V k
  have h : Γ ⊢[PRAAx] scalarDet (weightedGram w (rightMap (valueRows F X b N V) T b V k) b k x) k ≐
      scalarDet (weightedGram w (valueRows F X₀ b N k) b k x) k := by
    ipra_congr (scalarDet (weightedGram w (var 0) (var 1) (var 2) (var 3)) (var 2) : PTm 4)
      with [same, .eqRefl b, .eqRefl k, .eqRefl x] using [subst_scalarDet, subst_weightedGram]
  exact h.eqTrans (value_gram_det w F X₀ b N k x)

theorem restricted_value_gram_det_closed (w : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (scalarDet (weightedGram w
      (rightMap (valueRows (var 0) (var 1) (var 3) (var 4) (var 5)) (var 2) (var 3) (var 5) (var 6))
      (var 3) (var 6) (var 7)) (var 6) ≐
      scalarDet (coordinateGram w (var 0) (rightMap (var 1) (var 2) (var 4) (var 5) (var 6))
        (var 3) (var 4) (var 6) (var 7)) (var 6)) :=
  closeUniv 8 (restricted_value_gram_det w _ _ _ _ _ _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramTransport

namespace LeanProofs.IPRA.Analysis.GaussianFillingGramTransport

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramTransport
  (adjoint subst_adjoint coordinateGram subst_coordinateGram value_gram value_gram_at value_gram_det
    right_map_compose restricted_value_gram_det restricted_value_gram_det_closed)

end LeanProofs.IPRA.Analysis.GaussianFillingGramTransport
