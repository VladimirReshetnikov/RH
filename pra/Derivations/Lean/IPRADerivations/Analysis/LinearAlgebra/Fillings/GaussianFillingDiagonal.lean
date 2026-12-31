import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarListedDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCongruence
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDecodedDelta
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerMonomial
import IPRADerivations.Core.Chain

/-! # Diagonal operators on Gaussian fillings

Each diagram column may have its own dimension and list of diagonal
entries. Factoring the selected entries out of the rows of each minor
leaves an identity minor. On increasing fillings their product is the
Kronecker delta, so the full operator is again a diagonal table. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalFiniteProduct (qprod subst_qprod product_canonical)
open GaussianRationalHorner (qmul subst_qmul qmul_canonical)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantColumnScaling (weightedColumns determinant_scale_columns)
open private weightedRow from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarListedDiagonal (diagonal subst_diagonal cell_at)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at
  decodedFilling subst_decodedFilling decoded_valid diagramHeights subst_diagramHeights height_at
  decoded_identity_delta)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable
  subst_minorTable minor_at)
open TerminalFillingProductAction (dimension subst_dimension height subst_height
  fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalNullFrame.MinorSubst (minor_congr)
open TerminalNullFrame.MonomialValue (paired_product)
open TerminalWeylCoefficientSplit (identityMinor identityMinorTable subst_identityMinorTable
  identity_minor_lookup identityFilling identityFillingBody identity_filling_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A L P Q d m h i j k : PTm n}

private def diagonalBody : PTm 2 :=
  diagonal (entry (sndT (var 1)) (var 0)) (dimension (entry (fstT (var 1)) (var 0)))

/-- The kth input matrix has the entries of the kth list on its diagonal. -/
def diagonals (D L d : PTm n) := sequence diagonalBody d (pairT D L)

ipra_subst diagonals

theorem diagonals_at (D L : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (diagonals D L d) k ≐ diagonal (entry L k) (dimension (entry D k)) := by
  ipra_seq hk [diagonalBody,subst_diagonal,subst_entry,subst_dimension]

def selectedEntry : PTm 2 := entry (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def selectedProduct (L P h : PTm n) := qprod selectedEntry h (pairT L P)

ipra_subst selectedProduct

theorem selectedEntry_at (L P i : PTm n) :
    Γ ⊢[PRAAx] inst2 selectedEntry i (pairT L P) ≐ entry L (entry P i) := by
  ipra_eval [selectedEntry,subst_entry]

/-- Scale the columns of the transpose to extract the selected row factors.
This step works for arbitrary bounded selections, including repetitions. -/
theorem minor_diagonal (L : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h m) (hq : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] scalarDet (minorTable (diagonal L m) P Q m h) h ≐
      qmul (selectedProduct L P h) (identityMinor P Q h) := by
  refine (scalar_det_transpose _ _).eqSymm.eqTrans ?_
  refine (determinant_scale_columns selectedEntry (transpose (identityMinorTable P Q h) h h)
    _ h (pairT L P) ?_).eqTrans (qmul_congr (.eqRefl _) (scalar_det_transpose _ _))
  unfold weightedColumns weightedRow
  ipra_enter [hi,hj] with [hp,hq] using [subst_selectionIn,subst_minorTable,subst_diagonal,
    subst_transpose,subst_identityMinorTable,subst_cell,subst_qmul,subst_inst2]
  have u := selection_in_at hp hj
  have v := selection_in_at hq hi
  exact ipra_chain [transpose_lookup _ _ _ _ _ hi hj, minor_at _ _ _ _ _ _ _ hj hi u,
    recode_congr (cell_at _ _ _ _ u v), recode_eq _ (qmul_canonical _ _), qmul_commutative _ _,
    qmul_congr (selectedEntry_at _ _ _).eqSymm
      ((transpose_lookup _ _ _ _ _ hi hj).eqTrans (identity_minor_lookup _ _ _ _ _ hj hi)).eqSymm]

def selectedColumn : PTm 2 :=
  let x := fstT (var 1)
  let k := var 0
  selectedProduct (entry (sndT x) k) (entry (sndT (var 1)) k) (height (entry (fstT x) k))

/-- Product of all selected entries, grouped by diagram column. -/
def diagonalProduct (D L P d : PTm n) := qprod selectedColumn d (pairT (pairT D L) P)

ipra_subst diagonalProduct

theorem selectedColumn_at (D L P k : PTm n) :
    Γ ⊢[PRAAx] inst2 selectedColumn k (pairT (pairT D L) P) ≐
      selectedProduct (entry L k) (entry P k) (height (entry D k)) := by
  ipra_eval [selectedColumn,subst_selectedProduct,subst_entry,subst_height]

theorem value_diagonal (L : PTm n)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] value D (diagonals D L d) P Q d ≐
      qmul (diagonalProduct D L P d) (identityFilling P Q (diagramHeights D d) d) := by
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,hq] using [subst_diagramRowValid,subst_diagonals,subst_diagramHeights]
  ipra_scope k sh Δ shifting [D,L,P,Q,d]
  have id : Δ ⊢[PRAAx] inst2 identityFillingBody k (pairT P' (pairT Q' (diagramHeights D' d'))) ≐
      identityMinor (entry P' k) (entry Q' k) (height (entry D' k)) := by
    refine (identity_filling_body_at _ _ _ _).eqTrans ?_
    ipra_rw [height_at D' d' k hk]
  exact ipra_chain [factor_at _ _ _ _ _,
    minor_congr (diagonals_at D' L' hk) (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _),
    minor_diagonal (entry L' k) (diagram_row_at _ _ _ _ hp hk) (diagram_row_at _ _ _ _ hq hk),
    ← qmul_congr (selectedColumn_at _ _ _ _) id]

private def weightBody : PTm 2 :=
  let x := fstT (var 1)
  let d := sndT (var 1)
  diagonalProduct (fstT x) (sndT x) (decodedFilling (fstT x) d (var 0)) d

def diagonalWeights (D L d : PTm n) :=
  sequence weightBody (retainedFillingCount D d) (pairT (pairT D L) d)

ipra_subst diagonalWeights

theorem diagonalWeights_at (D L d : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] entry (diagonalWeights D L d) i ≐
      diagonalProduct D L (decodedFilling D d i) d := by
  ipra_seq hi [weightBody,subst_diagonalProduct,subst_decodedFilling]

theorem operator_diagonal_at (L : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (operator D (diagonals D L d) d) i j ≐
      qmul (delta i j) (diagonalProduct D L (decodedFilling D d i) d) :=
  ipra_chain [operator_at _ _ _ hi hj,
    value_diagonal L (decoded_valid _ _ _ hd) (decoded_valid _ _ _ hd), qmul_commutative _ _,
    qmul_congr (decoded_identity_delta D d i j hi hj) (.eqRefl _)]

theorem operator_diagonal_entry (L : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (operator D (diagonals D L d) d) i i ≐
      diagonalProduct D L (decodedFilling D d i) d :=
  ipra_chain [operator_diagonal_at L hd hi hi, qmul_congr (delta_equal _ _ (.eqRefl _)) (.eqRefl _),
    one_mul_canonical _ (product_canonical _ _ _)]

theorem operator_diagonal (L : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    Γ ⊢[PRAAx] operator D (diagonals D L d) d ≐
      diagonal (diagonalWeights D L d) (retainedFillingCount D d) := by
  ipra_table_ext [hi,hj] with [hd] using [subst_fillingValid,subst_retainedFillingCount,
    subst_operator,subst_diagonals,subst_diagonal,subst_diagonalWeights]
  exact ipra_chain [operator_diagonal_at _ hd hi hj,
    ← qmul_congr (.eqRefl _) (diagonalWeights_at _ _ _ hi), ← cell_at _ _ _ _ hi hj]

/-- The same table code results when each input is only value-equal
to its listed diagonal matrix. -/
theorem operator_diagonal_of (hd : Γ ⊢[PRAAx] fillingValid D d)
    (eq : Γ ⊢[PRAAx] sameValues D A (diagonals D L d) d) :
    Γ ⊢[PRAAx] operator D A d ≐ diagonal (diagonalWeights D L d) (retainedFillingCount D d) := by
  refine Prf.eqTrans ?_ (operator_diagonal L hd)
  ipra_table_ext [hi,hj] with [hd,eq] using [subst_fillingValid,subst_retainedFillingCount,
    subst_operator,subst_diagonals,subst_sameValues]
  exact operator_equal hd eq hi hj

#print axioms subst_diagonals
#print axioms diagonals_at
#print axioms subst_selectedProduct
#print axioms selectedEntry_at
#print axioms minor_diagonal
#print axioms subst_diagonalProduct
#print axioms selectedColumn_at
#print axioms value_diagonal
#print axioms subst_diagonalWeights
#print axioms diagonalWeights_at
#print axioms operator_diagonal_at
#print axioms operator_diagonal_entry
#print axioms operator_diagonal
#print axioms operator_diagonal_of

end LeanProofs.IPRA.Analysis.GaussianFillingAction
