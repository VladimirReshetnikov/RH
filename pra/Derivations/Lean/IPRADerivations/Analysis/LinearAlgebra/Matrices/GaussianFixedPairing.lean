import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAxisColumn

/-! # Reading a projected adjoint on a fixed coordinate

If P is self-adjoint and fixes v, then v* P E* = (E v)*.
For a coordinate vector this reads one row of a projected image. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFixedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap)
open GaussianSimpleEigenvalue (axis axis_row_canonical)
open SpreadCodedMatrixAlgebra (rightMap_canonical)
open SpreadMatrixTrace (same chain flip star pre post assoc reverse_product read)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P E V U k m r i j N : PTm n}

theorem fixed_pairing (hp : Γ ⊢[PRAAx] same (adjoint P k k) P k k)
    (fix : Γ ⊢[PRAAx] same (rightMap P V k k r) V k r)
    (ev : Γ ⊢[PRAAx] same (rightMap E V m k r) U m r) :
    Γ ⊢[PRAAx] same (rightMap (adjoint V k r) (rightMap P (adjoint E m k) k k m) r k m)
      (adjoint U m r) r m := by
  have f := chain (flip (pre (adjoint V k r) r hp))
    (chain (flip (reverse_product P V k k r)) (star fix))
  exact chain (flip (assoc _ _ _ _ _ _ _))
    (chain (post (adjoint E m k) m f) (chain (flip (reverse_product E V m k r)) (star ev)))

theorem fixed_row (W : PTm n) (hp : Γ ⊢[PRAAx] same (adjoint P k k) P k k)
    (fix : Γ ⊢[PRAAx] same (rightMap P V k k one) V k one)
    (ev : Γ ⊢[PRAAx] same (rightMap E V m k one) U m one)
    (a : Γ ⊢[PRAAx] axis V k i) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j N) :
    let R := rightMap P (adjoint E m k) k k m
    Γ ⊢[PRAAx] cell (rightMap R W k m N) i j ≐ cell (rightMap (adjoint U m one) W one m N) zero j := by
  intro R
  have e := chain (flip (assoc (adjoint V k one) R W one k m N))
    (post W N (fixed_pairing hp fix ev))
  exact (axis_row_canonical (rightMap_canonical R W k m N) a hi hj).eqSymm.eqTrans
    (read e (le_refl one) hj)

#print axioms fixed_pairing
#print axioms fixed_row

end LeanProofs.IPRA.Analysis.GaussianFixedColumns
