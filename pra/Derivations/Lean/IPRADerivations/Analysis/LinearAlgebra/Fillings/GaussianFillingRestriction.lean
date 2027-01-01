import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIdentityInputs
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMarkedRows

/-! # Restricting a filling operator to marked columns

The identity minors send each marked column to the increasing basis.
Cauchy–Binet computes the composite directly, without finding the
marked column in the enumeration or requiring it to be increasing. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianRightMapCode (table_eq_right_map)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual subst_scalarCellsEqual)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical)
open SpreadCodedMatrixAlgebra (rightMap_id_right_at subst_matId)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid marked_rows_at)
open TerminalFillingDiagramRows (diagramRowValid increasingFillings subst_increasingFillings)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d X Y r s i j : PTm n}

/-- An arbitrary input matrix may use noncanonical codes. Multiplying
by an identity preserves the Gaussian values of its entries. -/
theorem composition_identityInputs (D A d : PTm n) :
    Γ ⊢[PRAAx] sameValues D (composition D A (identityInputs D d) d) A d := by
  unfold sameValues
  ipra_enter [hk] using [subst_composition,subst_identityInputs]
  ipra_scope k sh Δ shifting [D,A,d]
  ipra_rw [composition_at D' A' (identityInputs D' d') hk] using [subst_scalarCellsEqual]
  dsimp only [composeAt]
  ipra_rw [identityInputs_at D' hk] using [subst_scalarCellsEqual,subst_rightMap]
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] using [subst_valueEqual,subst_cell,subst_rightMap,subst_matId,
    subst_entry,subst_dimension]
  exact equal_values_of_recode_equal _ _
    ((recode_congr (rightMap_id_right_at _ _ _ _ _ hi hj)).eqTrans (recode_eq _ (recode_canonical _)))

theorem matrix_restriction_at (A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hp : Γ ⊢[PRAAx] diagramRowValid D (entry X i) d)
    (hq : Γ ⊢[PRAAx] diagramRowValid D (entry Y j) d) :
    let L := increasingFillings D d
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (rightMap (matrix D A d X L r b)
      (matrix D (identityInputs D d) d L Y b s) r b s) i j ≐ cell (matrix D A d X Y r s) i j := by
  dsimp only
  have e := value_equal (composition_identityInputs D A d) hp hq
  exact ipra_chain [← matrix_mul D A (identityInputs D d) d X Y hi hj hp hq,
    matrix_at D (composition D A (identityInputs D d) d) d X Y hi hj, e, ← matrix_at D A d X Y hi hj]

theorem operator_restriction (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hy : Γ ⊢[PRAAx] markedRowsValid D Y d s) :
    let L := increasingFillings D d
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] rightMap (operator D A d) (matrix D (identityInputs D d) d L Y b s) b b s ≐
      matrix D A d L Y b s := by
  dsimp only
  refine Prf.eqSymm (table_eq_right_map _ _ _ _ _ _ _ ?_)
  unfold sameCells sameList
  ipra_enter [hi,hj] with [hd,hy] using [subst_fillingValid,subst_markedRowsValid,
    subst_operator,subst_matrix,subst_identityInputs,subst_rightMap,subst_increasingFillings,
    subst_retainedFillingCount]
  ipra_scope [i,j] sh Δ shifting [A]
  exact (matrix_restriction_at A' hi hj (increasing_valid _ _ hd hi) (marked_rows_at _ _ _ _ _ hy hj)).eqSymm

#print axioms composition_identityInputs
#print axioms matrix_restriction_at
#print axioms operator_restriction

end LeanProofs.IPRA.Analysis.GaussianFillingAction
