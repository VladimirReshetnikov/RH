import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixEvaluation

/-! # Right multiplication of a rational polynomial matrix by a constant matrix

Apply the same rational change to each coefficient slice. For a matrix
of real integers in Gaussian coordinates, this action commutes with
evaluation at every Gaussian rational point. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell scalarShape table_scalar_shape)
open GaussianIntegerCells (integerRect integerRect_at subst_integerRect)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open RationalGaussianProduct (project project_at subst_project)
open RationalGaussianEmbedding (embed_congr)
open RationalGraphColumns (changeTable subst_changeTable change_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightAction (A B r k s m : PTm n) :=
  changeTable A (project B k s) r k s (pred m)

ipra_subst rightAction [subst_changeTable,subst_project]

theorem rightAction_shape (A B r k s m : PTm n) :
    Γ ⊢[PRAAx] scalarShape (rightAction A B r k s m) r s :=
  table_scalar_shape _ _ _ _

open private changeBody coefficientBody changeData from IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphSlices in
theorem rightAction_width (A B r k s m i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] length (cell (rightAction A B r k s m) i j) ≐ m := by
  let x := changeData A (project B k s) r k s
  have e : Γ ⊢[PRAAx] cell (rightAction A B r k s m) i j ≐
      sequence coefficientBody (succ (pred m)) (pairT x (pairT i j)) := by
    ipra_table hi hj [changeBody,subst_sequence]
  exact ipra_chain [congrFst e, sequence_length _ _ _, ← Common.pos_of_one_le hm]

open private value_at_degree from IPRADerivations.Analysis.Polynomials.Horner.RationalMatrixEvaluation in
theorem rightAction_cell (A B r k s m z i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hB : Γ ⊢[PRAAx] integerRect B k s) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (matrixAt (rightAction A B r k s m) r s m z) i j ≐
      cell (rightMap (matrixAt A r k m z) B r k s) i j := by
  have p := Common.pos_of_one_le hm
  refine (matrixAt_cell _ _ _ _ _ _ _ hi hj).eqTrans ((value_at_degree z (.eqRefl _) p).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))
  refine change_evaluation A (project B k s) r k s (pred m) z i j (matrixAt A r k m z) B hi hj ?_
  ipra_enter [ht] with [hB,hi,hj,p] using [subst_integerRect,subst_project,subst_cell,
    subst_matrixAt,RationalPolynomialDot.subst_value]
  ipra_scope t sh Δ shifting [A,r,k,m,z,i]
  exact .andI ((matrixAt_cell A' r' k' m' z' i' t hi ht).eqTrans (value_at_degree z' (.eqRefl _) p))
    ((integerRect_at hB ht hj).andE₂.eqTrans (embed_congr (project_at _ ht hj).eqSymm))

#print axioms subst_rightAction
#print axioms rightAction_shape
#print axioms rightAction_width
#print axioms rightAction_cell

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
