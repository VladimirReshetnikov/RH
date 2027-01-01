import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialSelectors
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianFirstBlockDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFrontGram

/-! # Initial Gram minors after adjoining the final basis vector

The new first column contributes a unit pivot. Removing its row and
column from a leading Gram minor leaves the original leading minor in
the same order, including the empty minor. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFrontGram (frontBlock subst_frontBlock gram_pivot gram_first gram_interior)
open GaussianInitialSelectors (initialRows subst_initialRows initial_at initial_in)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalar_det_canonical scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open SpreadOrthogonalProjector (adjoint gram subst_gram product_canonical)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selection_in_at)
open TerminalFirstBlockDeterminant (scalar_det_first_block zeroAfterFirstColumn tail_lookup subst_tailTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W m : PTm n}

theorem initial_gram_at (A r : PTm n) {h i j : PTm n} (size : Γ ⊢[PRAAx] le h m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (minorTable (gram A r m) (initialRows h) (initialRows h) m h) i j ≐
      cell (gram A r m) i j :=
  ipra_chain [minor_at _ _ _ _ _ _ _ hi hj (selection_in_at (initial_in h m size) hi),
    recode_congr (cell_congr (.eqRefl _) (initial_at _ _ hi) (initial_at _ _ hj)),
    recode_eq _ (product_canonical (adjoint A r m) A m r m i j
      (lt_of_lt_of_le hi size) (lt_of_lt_of_le hj size))]

theorem front_minor (h : PTm n) (f : Γ ⊢[PRAAx] frontBlock F W m) (size : Γ ⊢[PRAAx] le h m) :
    Γ ⊢[PRAAx] scalarDet (minorTable (gram F (succ m) (succ m))
        (initialRows (succ h)) (initialRows (succ h)) (succ m) (succ h)) (succ h) ≐
      scalarDet (minorTable (gram W m m) (initialRows h) (initialRows h) m h) h := by
  let A := minorTable (gram F (succ m) (succ m))
    (initialRows (succ h)) (initialRows (succ h)) (succ m) (succ h)
  have hz : Γ ⊢[PRAAx] lt zero (succ h) := Common.one_le_succ h
  have large := Order.succ_le_succ size
  have zeros : Γ ⊢[PRAAx] zeroAfterFirstColumn A h zero := by
    unfold zeroAfterFirstColumn
    ipra_enter [hj] with [f,size,large,hz] using [A,subst_cell,subst_qzero,subst_frontBlock,
      subst_minorTable,subst_initialRows,subst_gram]
    exact (initial_gram_at _ _ large hz (Order.succ_le_succ hj)).eqTrans
      (gram_first f (lt_of_lt_of_le hj size))
  have pivot := (initial_gram_at F (succ m) large hz hz).eqTrans (gram_pivot f)
  refine ipra_chain [scalar_det_first_block A h zeros,qmul_congr pivot (.eqRefl _),
    one_mul_canonical _ (scalar_det_canonical _ _),scalar_det_congr _ _ _ ?_]
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [f,size,large] using [A,subst_cell,subst_valueEqual,subst_frontBlock,
    subst_minorTable,subst_initialRows,subst_gram,subst_tailTable]
  exact value_equal_of_code (ipra_chain [tail_lookup _ _ _ _ hi hj,
    initial_gram_at _ _ large (Order.succ_le_succ hi) (Order.succ_le_succ hj),
    gram_interior f (lt_of_lt_of_le hi size) (lt_of_lt_of_le hj size),← initial_gram_at _ _ size hi hj])

#print axioms initial_gram_at
#print axioms front_minor

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
