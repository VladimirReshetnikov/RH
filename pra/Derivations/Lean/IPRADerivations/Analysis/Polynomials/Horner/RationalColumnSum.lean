import IPRADerivations.Analysis.Polynomials.Horner.RationalMatrixEvaluation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Rowwise sum of rational polynomial columns

Transpose the input list to collect all polynomials at a given row.
A single row of ones adds their coefficients at the declared width,
so evaluation commutes with the sum even for an empty list. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianIntegerCell (isIntCell_qone isIntCell_congr)
open GaussianIntegerCells (integerRect integerRow)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalFubini (row)
open GaussianRationalHorner (horner_canonical)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open RationalPolynomialDeterminantTermsGaussianEmbedding (coefficients_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N m l p : PTm n}

private theorem one_at {i : PTm n} (hi : Γ ⊢[PRAAx] lt i one) (hp : Γ ⊢[PRAAx] lt p P) :
    Γ ⊢[PRAAx] cell (table (var 2) one P qone) i p ≐ qone := by
  ipra_table hi hp

private theorem one_integer (P : PTm n) : Γ ⊢[PRAAx] integerRect (table (var 2) one P qone) one P := by
  unfold integerRect integerRow
  ipra_enter [hi,hp] using [subst_cell,subst_table,subst_qone]
  exact isIntCell_congr (one_at hi hp).eqSymm isIntCell_qone

private def sumColumnsBody : PTm 2 :=
  let P := fstT (sndT (var 1))
  let m := sndT (sndT (var 1))
  entry (applyMatrix (table (var 2) one P qone) one P (entry (fstT (var 1)) (var 0)) m) zero

/-- Sum P columns of N polynomials, reading m coefficients per polynomial. -/
def sumColumns (H P N m : PTm n) :=
  sequence sumColumnsBody N (pairT (transpose H P N) (pairT P m))

ipra_subst sumColumns [subst_transpose]

theorem sumColumns_length (H P N m : PTm n) :
    Γ ⊢[PRAAx] length (sumColumns H P N m) ≐ N := sequence_length _ _ _

theorem sumColumns_at (H P m : PTm n) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] entry (sumColumns H P N m) l ≐
      entry (applyMatrix (table (var 2) one P qone) one P (entry (transpose H P N) l) m) zero := by
  refine (sequence_decode sumColumnsBody hl).eqTrans ?_
  ipra_eval [sumColumnsBody,subst_entry,subst_applyMatrix,subst_table,subst_qone]

theorem sumColumns_width (H P : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] length (entry (sumColumns H P N m) l) ≐ m :=
  (congrFst (sumColumns_at H P m hl)).eqTrans (applyMatrix_width _ _ _ hm (le_refl one))

/-- The summand at row l and column p, with parameter (H,(m,z)). -/
def sumCell : PTm 3 :=
  value (entry (entry (fstT (var 2)) (var 1)) (var 0))
    (fstT (sndT (var 2))) (sndT (sndT (var 2)))

theorem sumCell_at (H m z l p : PTm n) :
    Γ ⊢[PRAAx] inst3 sumCell l p (pairT H (pairT m z)) ≐ value (entry (entry H p) l) m z := by
  ipra_eval [sumCell,subst_value,subst_entry]

private theorem value_congr_row {A B : PTm n} (m z : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] value A m z ≐ value B m z :=
  evaluate_congr (coefficients_congr e (.eqRefl m)) (.eqRefl z)

theorem sumColumns_value (H P z : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] value (entry (sumColumns H P N m) l) m z ≐ row sumCell l P (pairT H (pairT m z)) := by
  refine ipra_chain [value_congr_row m z (sumColumns_at H P m hl),
    applyMatrix_value _ z hm (one_integer P) (le_refl one),
    right_map_cell _ _ _ _ _ _ _ (le_refl one) (le_refl one),?_]
  ipra_qsum_congr [hp] with [hl] using
    [scalarDot,row,subst_scalarData,subst_table,subst_qone,subst_evaluated,subst_entry,subst_transpose]
  ipra_scope p sh Δ shifting [H,P,N,l,m,z]
  have e := (evaluated_at (entry (transpose H' P' N') l') m' z' hp).eqTrans
    (value_congr_row m' z' (transpose_lookup _ _ _ _ _ hl hp))
  exact ipra_chain [scalar_body_at _ _ _ _ _, qmul_congr (one_at (le_refl one) hp) e,
    qmul_commutative _ _, qmul_one_right _ (horner_canonical _ _ _), ← sumCell_at H' m' z' l' p]

#print axioms subst_sumColumns
#print axioms sumColumns_length
#print axioms sumColumns_at
#print axioms sumColumns_width
#print axioms sumCell_at
#print axioms sumColumns_value

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
