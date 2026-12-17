import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingAction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCongruence

/-! Multiplication of rational actions is the action of the
pointwise product. The rational equality is entrywise and does not
prescribe the codes chosen for either product. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)
open GaussianFillingAction (operator subst_operator realInputs subst_realInputs operator_real
  identities subst_identities composition subst_composition composeAt composition_at operator_inverse)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse subst_leftInverse
  left_inverse embedded_identity)
open RationalGaussianProduct (matrix_real project subst_project embeds embed_project project_full)
open TerminalRealPivotRows (subst_realMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianFillingAction (sameValues operator_mul operator_equal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarCellsEqual subst_scalarCellsEqual scalarRowEqual)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalArgmin (subst_rationalEq)
open RationalGaussianEmbedding (rational_equal_of_embed)
open RationalMatrixAlgebra

private def body : PTm 2 :=
  let b := size (fstT (var 1)) (var 0)
  let x := sndT (var 1)
  matMul (entry (fstT x) (var 0)) (entry (sndT x) (var 0)) b b b

def product (D C A d : PTm n) := sequence body d (pairT D (pairT C A))
ipra_subst product

theorem product_at (D C A : PTm n) {d k : PTm n} (hk : Γ ⊢[PRAAx] lt k d) :
    let b := size D k
    Γ ⊢[PRAAx] entry (product D C A d) k ≐ matMul (entry C k) (entry A k) b b b := by
  intro b
  refine (sequence_decode body (x := pairT D (pairT C A)) hk).eqTrans ?_
  ipra_eval [body,subst_matMul,subst_size,subst_entry]

theorem matrix_product (C A b : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (rightMap (matrix C b b) (matrix A b b) b b b)
      (matrix (matMul C A b b b) b b) b := by
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] using [subst_valueEqual,subst_cell,subst_rightMap,subst_matrix,subst_matMul]
  ipra_scope [i,j] sh Δ shifting [C,A,b]
  have e := (matrix_lookup (matMul C' A' b' b' b') _ _ _ _ hi hj).eqTrans
    (matMul_cell_rightMap _ _ _ _ _ _ _ hi hj)
  exact equal_values_of_recode_equal _ _ (recode_congr e.eqSymm)

theorem lift_product (D C A d : PTm n) :
    Γ ⊢[PRAAx] sameValues D (composition D (lift D C d) (lift D A d) d)
      (lift D (product D C A d) d) d := by
  unfold sameValues
  ipra_enter [hk] using [subst_scalarCellsEqual,subst_dimension,subst_entry,
    subst_composition,subst_lift,subst_product]
  ipra_scope k sh Δ shifting [D,C,A,d]
  ipra_rw [composition_at D' (lift D' C' d') (lift D' A' d') hk,
    lift_at (Syn.shift D) (product (Syn.shift D) (Syn.shift C) (Syn.shift A) (Syn.shift d)) hk]
  dsimp only [composeAt]
  ipra_rw [lift_at D' C' (d := d') hk, lift_at D' A' (d := d') hk,
    product_at (Syn.shift D) (Syn.shift C) (Syn.shift A) hk]
  exact matrix_product _ _ _

theorem action_product (D C A d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] matEq (matMul (action D C d) (action D A d) b b b)
      (action D (product D C A d) d) b b := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hd] using [subst_fillingValid,subst_rationalEq,subst_cell,subst_matMul,
    subst_action,subst_product,subst_retainedFillingCount]
  ipra_scope [i,j] sh Δ shifting [D,C,A,d]
  have e := RationalGaussianProduct.product_cell (action_embeds D' C' d' hd)
    (action_embeds D' A' d' hd) hi hj
  have r := RationalGaussianProduct.at_cell (action_embeds D' (product D' C' A' d') d' hd) hi hj
  exact rational_equal_of_embed _ _ (e.eqTrans ((operator_mul D' _ _ d' hd hi hj).eqSymm.eqTrans
    ((operator_equal hd (lift_product D' C' A' d') hi hj).eqTrans r.eqSymm)))

#print axioms lift_product
#print axioms action_product

end LeanProofs.IPRA.Analysis.RationalFillingAction
