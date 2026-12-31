import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMatrix
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.Core.Chain

/-! # Adjoint and Gram matrices of the Gaussian filling action

Conjugate transposition exchanges the selections of every minor. The
identity on products of minors then combines with Cauchy–Binet to give
the Gram matrix on increasing fillings. The input codes need no
normalization, and the outer lists of selections can be rectangular. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.Table (sameCells sameList)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalConjugationFiniteOperations (point_product point_body_at)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRightMapCode (table_eq_right_map right_map_congr)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianTranslatedNonconstant (recode_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram involution)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at
  increasingFillings subst_increasingFillings)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable
  subst_minorTable minor_at)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)
open TerminalNullFrame.MinorSubst (minor_congr)
open TerminalRowGramChange (adjoint_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A B P Q d m h k r s i j : PTm n}

private def adjointBody : PTm 2 :=
  let b := dimension (entry (fstT (var 1)) (var 0))
  adjoint (entry (sndT (var 1)) (var 0)) b b

/-- Take the adjoint in each column of the diagram, in its own dimension. -/
def adjoints (D A d : PTm n) := sequence adjointBody d (pairT D A)

def grams (D A d : PTm n) := composition D (adjoints D A d) A d

ipra_subst adjoints
ipra_subst grams

theorem adjoints_at (D A : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    let b := dimension (entry D k)
    Γ ⊢[PRAAx] entry (adjoints D A d) k ≐ adjoint (entry A k) b b := by
  dsimp only
  ipra_seq hk [adjointBody,subst_adjoint,subst_entry,subst_dimension]

theorem grams_at (D A : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    let b := dimension (entry D k)
    Γ ⊢[PRAAx] entry (grams D A d) k ≐ gram (entry A k) b b :=
  (composition_at _ _ _ hk).eqTrans (right_map_congr _ _ _ (adjoints_at D A hk) (.eqRefl _))

theorem minorTable_adjoint (A : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h m) (hq : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] minorTable (adjoint A m m) P Q m h ≐ adjoint (minorTable A Q P m h) h h := by
  ipra_table_ext [hi,hj] with [hp,hq] using [subst_selectionIn,subst_minorTable,subst_adjoint]
  have u := selection_in_at hp hi
  have v := selection_in_at hq hj
  exact ipra_chain [minor_at _ _ _ _ _ _ _ hi hj u, recode_congr (adjoint_at _ _ _ _ _ v u),
    ← involution _, point_congr (involution _), ← point_congr (minor_at _ _ _ _ _ _ _ hj hi v),
    ← adjoint_at _ _ _ _ _ hj hi]

theorem minor_adjoint (A : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h m) (hq : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] scalarDet (minorTable (adjoint A m m) P Q m h) h ≐
      point (scalarDet (minorTable A Q P m h) h) := by
  ipra_rw [minorTable_adjoint A hp hq] using [subst_scalarDet]
  exact adjoint_determinant _ _

theorem value_adjoint (A : PTm n)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] value D (adjoints D A d) P Q d ≐ point (value D A Q P d) := by
  refine Prf.eqTrans ?_ (point_product _ _ _).eqSymm
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,hq] using [subst_diagramRowValid,subst_adjoints]
  ipra_scope k sh Δ shifting [D,A,P,Q]
  rw [point_body_at]
  exact ipra_chain [factor_at _ _ _ _ _,
    minor_congr (adjoints_at D' A' hk) (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _),
    minor_adjoint (entry A' k) (diagram_row_at _ _ _ _ hp hk) (diagram_row_at _ _ _ _ hq hk),
    ← point_congr (factor_at _ _ _ _ _)]

theorem matrix_adjoint_at (D A d X Y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hp : Γ ⊢[PRAAx] diagramRowValid D (entry X i) d)
    (hq : Γ ⊢[PRAAx] diagramRowValid D (entry Y j) d) :
    Γ ⊢[PRAAx] cell (matrix D (adjoints D A d) d X Y r s) i j ≐
      cell (adjoint (matrix D A d Y X s r) s r) i j :=
  ipra_chain [matrix_at _ _ _ _ _ hi hj, value_adjoint A hp hq,
    ← point_congr (matrix_at _ _ _ _ _ hj hi), ← adjoint_at _ _ _ _ _ hj hi]

theorem operator_adjoint (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] operator D (adjoints D A d) d ≐ adjoint (operator D A d) b b := by
  dsimp only
  ipra_table_ext [hi,hj] with [hd] using [subst_fillingValid,subst_retainedFillingCount,
    subst_operator,subst_adjoints,subst_adjoint]
  exact matrix_adjoint_at _ _ _ _ _ hi hj (increasing_valid _ _ hd hi) (increasing_valid _ _ hd hj)

/-- The cross Gram formula allows arbitrary valid selections on the two
outside lists. Only the common summation index uses increasing fillings. -/
theorem matrix_cross_gram_at (D A B d X Y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hp : Γ ⊢[PRAAx] diagramRowValid D (entry X i) d)
    (hq : Γ ⊢[PRAAx] diagramRowValid D (entry Y j) d) :
    let L := increasingFillings D d
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (matrix D (composition D (adjoints D A d) B d) d X Y r s) i j ≐
      cell (rightMap (adjoint (matrix D A d L X b r) b r) (matrix D B d L Y b s) r b s) i j := by
  dsimp only
  refine (matrix_mul _ _ _ _ _ _ hi hj hp hq).eqTrans ?_
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hu] with [hd,hi,hp] using [subst_fillingValid,subst_diagramRowValid,subst_entry,
    subst_scalarData,subst_adjoint,subst_matrix,subst_increasingFillings,subst_retainedFillingCount,
    subst_adjoints]
  exact ipra_chain [scalar_body_at _ _ _ _ _,
    qmul_congr (matrix_adjoint_at _ _ _ _ _ hi hu hp (increasing_valid _ _ hd hu)) (.eqRefl _),
    ← scalar_body_at _ _ _ _ _]

theorem operator_cross_gram (A B : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] operator D (composition D (adjoints D A d) B d) d ≐
      rightMap (adjoint (operator D A d) b b) (operator D B d) b b b := by
  dsimp only
  refine table_eq_right_map _ _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] with [hd] using [subst_fillingValid,subst_retainedFillingCount,
    subst_operator,subst_adjoints,subst_adjoint,subst_rightMap,subst_composition]
  exact matrix_cross_gram_at _ _ _ _ _ _ hd hi hj
    (increasing_valid _ _ hd hi) (increasing_valid _ _ hd hj)

theorem operator_gram (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] operator D (grams D A d) d ≐ gram (operator D A d) b b :=
  operator_cross_gram A A hd

#print axioms subst_adjoints
#print axioms subst_grams
#print axioms adjoints_at
#print axioms grams_at
#print axioms minorTable_adjoint
#print axioms minor_adjoint
#print axioms value_adjoint
#print axioms matrix_adjoint_at
#print axioms operator_adjoint
#print axioms matrix_cross_gram_at
#print axioms operator_cross_gram
#print axioms operator_gram

end LeanProofs.IPRA.Analysis.GaussianFillingAction
