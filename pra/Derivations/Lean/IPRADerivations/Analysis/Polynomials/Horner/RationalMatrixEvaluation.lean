import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianProjection
import IPRADerivations.Analysis.Polynomials.Horner.RationalConstantEvaluation
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalGraphEvaluation
import IPRADerivations.Core.Chain

/-! # Acting on a column of rational polynomials

Store the polynomials as one row and change its coefficients by the
transpose of the rational matrix. Evaluation then gives the original
left action on the column, including for an empty inner dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianIntegerCells (integerRect integerRect_at subst_integerRect)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_row_length)
open GaussianRationalMonicReduction (singleton singleton_lookup subst_singleton evaluate_congr)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalGaussianProduct (project project_at subst_project)
open RationalGaussianEmbedding (embed_congr)
open RationalGraphColumns (changeTable subst_changeTable change_evaluation_transpose changeTable_at slice_at subst_slice)
open RationalMatrixAlgebra (matMul matMul_cell_ext)
open RationalPolynomialDeterminantTermsGaussianEmbedding (coefficients_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m r k i l j : PTm n}

private def evalBody : PTm 3 :=
  value (entry (fstT (var 2)) (var 0)) (fstT (sndT (var 2))) (sndT (sndT (var 2)))

/-- Evaluate each of the first k lists at z using its m descending coefficients. -/
def evaluated (H k m z : PTm n) := table evalBody k one (pairT H (pairT m z))

ipra_subst evaluated [subst_table]

theorem evaluated_at (H m z : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] cell (evaluated H k m z) i zero ≐ value (entry H i) m z := by
  ipra_table hi (le_refl one) [evalBody,subst_value,subst_entry]

/-- One output list of m coefficients per row of A, for positive width m. -/
def applyMatrix (A r k H m : PTm n) :=
  entry (changeTable (singleton H) (transpose (project A r k) r k) one k r (pred m)) zero

ipra_subst applyMatrix [subst_entry,subst_changeTable,subst_singleton,subst_transpose,subst_project]

theorem applyMatrix_length (A r k H m : PTm n) :
    Γ ⊢[PRAAx] length (applyMatrix A r k H m) ≐ r :=
  table_row_length _ _ _ _ _ (le_refl one)

open private changeBody coefficientBody changeData from IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphSlices in
theorem applyMatrix_width (A k H : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] length (entry (applyMatrix A r k H m) l) ≐ m := by
  let x := changeData (singleton H) (transpose (project A r k) r k) one k r
  have e : Γ ⊢[PRAAx] entry (applyMatrix A r k H m) l ≐
      sequence coefficientBody (succ (pred m)) (pairT x (pairT zero l)) := by
    ipra_table (le_refl one) hl [changeBody,subst_sequence]
  exact ipra_chain [congrFst e, sequence_length _ _ _, ← Common.pos_of_one_le hm]

theorem applyMatrix_at (A k H : PTm n) (hl : Γ ⊢[PRAAx] lt l r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (entry (applyMatrix A r k H m) l) j ≐
      cell (matMul (project A r k) H r k m) l j := by
  have p := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  refine (changeTable_at (singleton H) (transpose (project A r k) r k) k (le_refl one) hl
    (lt_congr (.eqRefl _) p hj)).eqTrans (matMul_cell_ext (le_refl one) hl hl hj ?_)
  ipra_enter [hi] with [hl] using [subst_slice,subst_project,subst_transpose,subst_singleton]
  ipra_scope i sh Δ shifting [H,j]
  have e := (slice_at (singleton H') j' (le_refl one) hi).eqTrans
    (entry_congr (entry_congr (singleton_lookup H') (.eqRefl i)) (.eqRefl j'))
  exact (RationalAlgebra.multiply_commutative _ _).eqTrans
    (RationalAlgebra.multiply_congr (transpose_lookup _ _ _ _ _ hi hl) e)

private theorem value_at_degree {P Q : PTm n} (z : PTm n)
    (e : Γ ⊢[PRAAx] P ≐ Q) (p : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] value P m z ≐ RationalPolynomialDot.value Q (pred m) z :=
  evaluate_congr (coefficients_congr e p) (.eqRefl z)

theorem applyMatrix_value (H z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] integerRect A r k) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] value (entry (applyMatrix A r k H m) l) m z ≐
      cell (rightMap A (evaluated H k m z) r k one) l zero := by
  have p := Common.pos_of_one_le hm
  refine (value_at_degree z (.eqRefl _) p).eqTrans (Prf.eqTrans ?_
    (right_map_cell A (evaluated H k m z) r k one l zero hl (le_refl one)).eqSymm)
  refine change_evaluation_transpose (singleton H) (transpose (project A r k) r k) one k r
    (pred m) z zero l A (evaluated H k m z) (le_refl one) hl ?_
  ipra_enter [hi] with [hA,hl,p] using [subst_integerRect,subst_transpose,subst_project,subst_cell,
    subst_singleton,subst_evaluated,RationalPolynomialDot.subst_value]
  ipra_scope i sh Δ shifting [A,r,k,m,H,z,l]
  have w := (transpose_lookup (project A' r' k') r' k' i l' hi hl).eqTrans (project_at _ hl hi)
  exact .andI ((integerRect_at hA hl hi).andE₂.eqTrans (embed_congr w.eqSymm))
    ((evaluated_at H' m' z' hi).eqTrans (value_at_degree z'
      (entry_congr (singleton_lookup H').eqSymm (.eqRefl i)) p))

#print axioms subst_evaluated
#print axioms evaluated_at
#print axioms subst_applyMatrix
#print axioms applyMatrix_length
#print axioms applyMatrix_width
#print axioms applyMatrix_at
#print axioms applyMatrix_value

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
