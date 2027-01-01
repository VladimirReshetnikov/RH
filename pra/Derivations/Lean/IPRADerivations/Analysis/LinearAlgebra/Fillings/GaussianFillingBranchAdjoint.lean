import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranch
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSamples

/-! # Reading an extended filling with the adjoint branching map

Cauchy–Binet evaluates the adjoint on an arbitrary column of minors
without searching for the extended selector in the increasing basis.
The original input matrices may contain noncanonical Gaussian codes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual subst_scalarCellsEqual)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical)
open SpreadCodedMatrixAlgebra (matId subst_matId adjoint_id rightMap_id_left_at)
open SpreadMatrixTrace (post read)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid increasingFillings decodedFilling)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d X r i : PTm n}

namespace GaussianFillingAction

private theorem adjoint_id_action (W m : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (rightMap (adjoint (matId m) m m) W m m m) W m := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] using [subst_valueEqual,subst_cell,subst_rightMap,subst_adjoint,subst_matId]
  ipra_scope [i,j] sh Δ shifting [W,m]
  have e := read (post W' m' (adjoint_id m')) hi hj
  have a := e.eqTrans (rightMap_id_left_at W' m' m' i j hi hj)
  exact equal_values_of_recode_equal _ _ ((recode_congr a).eqTrans (recode_eq _ (recode_canonical _)))

theorem adjoint_identityInputs_composition (D W d : PTm n) :
    Γ ⊢[PRAAx] sameValues D (composition D (adjoints D (identityInputs D d) d) W d) W d := by
  unfold sameValues
  ipra_enter [hk] using [subst_composition,subst_adjoints,subst_identityInputs]
  ipra_scope k sh Δ shifting [D,W,d]
  ipra_rw [composition_at D' (adjoints D' (identityInputs D' d') d') W' hk] using [subst_scalarCellsEqual]
  dsimp only [composeAt]
  ipra_rw [adjoints_at D' (identityInputs D' d') hk,identityInputs_at D' hk] using
    [subst_scalarCellsEqual,subst_rightMap,subst_adjoint]
  exact adjoint_id_action _ _

/-- Any list of marked rows can be read against the increasing basis
by applying the adjoint of the corresponding identity minors. -/
theorem adjoint_vector_at (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i r) (hp : Γ ⊢[PRAAx] diagramRowValid D (entry X i) d) :
    let b := retainedFillingCount D d
    let U := matrix D (identityInputs D d) d (increasingFillings D d) X b r
    Γ ⊢[PRAAx] cell (rightMap (adjoint U b r) (vector D W d) r b one) i zero ≐
      value D W (entry X i) (columns D d) d := by
  let Y := sequence (var 1) one (columns D d)
  have hz : Γ ⊢[PRAAx] lt zero one := Order.lt_succ_of_le (le_refl _)
  have col : Γ ⊢[PRAAx] entry Y zero ≐ columns D d := by ipra_seq hz
  have hq : Γ ⊢[PRAAx] diagramRowValid D (entry Y zero) d := by
    ipra_rw [col] using [subst_diagramRowValid]
    exact columns_valid D d hd
  refine (matrix_cross_gram_at D (identityInputs D d) W d X Y hd hi hz hp hq).eqSymm.eqTrans ?_
  refine (matrix_at _ _ _ _ _ hi hz).eqTrans ((value_equal (adjoint_identityInputs_composition D W d)
    hp hq).eqTrans ?_)
  ipra_rw [col] using [subst_value]

#print axioms adjoint_identityInputs_composition
#print axioms adjoint_vector_at

end GaussianFillingAction

namespace GaussianFillingBranch

open GaussianFillingAction (vector value subst_value columns adjoint_vector_at)

theorem embedding_adjoint_vector (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount A d)) :
    let r := retainedFillingCount D d
    let s := retainedFillingCount A d
    Γ ⊢[PRAAx] cell (rightMap (adjoint (embedding A D d) r s) (vector D W d) s r one) i zero ≐
      value D W (extend A D (decodedFilling A d i) d) (columns D d) d := by
  refine (adjoint_vector_at W hd hi (embedded_at ha b hi).andE₁).eqTrans ?_
  ipra_rw [embedded_entry D hi] using [subst_value]

#print axioms embedding_adjoint_vector

end GaussianFillingBranch

end LeanProofs.IPRA.Analysis
