import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelUpdate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianVandermondeSolve
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerPowers

/-! # The integer power grid after a grouped matrix substitution

The original grid has column j consisting of ordinary powers of j.
For the transformed grid, first specialize the labels at Kronecker
powers of j, then substitute and evaluate the monomials. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianMatrixColumn (column)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPowerColumn (powerColumn power_column_at subst_powerColumn)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector)
open TerminalNullFrame.MonomialValue (monomial subst_monomial)

variable {n : ℕ} {Γ : List (Fm PTm n)} {e j m : PTm n}

def gridPoint (E M b j : PTm n) :=
  powerVector b (naturalPoint j) (coordinateCount E M)

def gridImage (E A M b j : PTm n) :=
  updateLabels E A (gridPoint E M b j) M

ipra_subst [gridPoint,gridImage]

private def gridBody : PTm 3 :=
  let u := var 2
  let E := fstT u
  let A := fstT (sndT u)
  let M := fstT (sndT (sndT u))
  let b := sndT (sndT (sndT u))
  monomial (gridImage E A M b (var 1)) b (coordinateCount E M) (var 0)

def grid (E A M b m : PTm n) :=
  table gridBody m m (pairT E (pairT A (pairT M b)))

ipra_subst grid

theorem grid_at (E A M b : PTm n) (he : Γ ⊢[PRAAx] lt e m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (grid E A M b m) e j ≐
      monomial (gridImage E A M b j) b (coordinateCount E M) e := by
  ipra_table he hj [gridBody,subst_monomial,subst_gridImage,subst_coordinateCount]

theorem grid_column (E A M b : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] column (grid E A M b m) j
      (monomialColumn (gridImage E A M b j) b (coordinateCount E M) m) m := by
  unfold column
  ipra_enter [he] with [hj] using
    [subst_cell,subst_grid,subst_monomialColumn,subst_gridImage,subst_coordinateCount]
  exact (grid_at _ _ _ _ he hj).eqTrans (monomial_column_at _ _ _ _ _ he).eqSymm

theorem original_column (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] column (GaussianVandermondeSolve.matrix m) j (powerColumn (naturalPoint j) m) m := by
  unfold column
  ipra_enter [he] with [hj] using
    [subst_cell,GaussianVandermondeSolve.subst_matrix,subst_powerColumn,subst_naturalPoint]
  exact (GaussianVandermondeSolve.matrix_at he hj).eqTrans (power_column_at _ _ _ he).eqSymm

#print axioms subst_gridPoint
#print axioms subst_gridImage
#print axioms subst_grid
#print axioms grid_at
#print axioms grid_column
#print axioms original_column

end LeanProofs.IPRA.Analysis.GaussianFillingAction
