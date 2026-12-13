import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstColumn

/-! Rows of the two products give the determinant charges and the
minors on the original source directions, respectively. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarData subst_scalarData
  scalar_body_at productBody productData subst_productData product_body_at matrixProduct
  subst_matrixProduct product_lookup)
open GaussianRationalFiniteSum (sum_congr_bounded multiply_body_at sum_multiply)
open GaussianRationalFubini (row column rowFirst columnFirst row_entry column_entry
  row_sum_at column_sum_at fubini)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianRationalFiniteProduct (qprod subst_qprod)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open TerminalFillingKronecker (labelRange subst_labelRange)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalProductAlgebra (product_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionData (X Y G C m S V : PTm n) :=
  pairT (pairT S V) (pairT (pairT G C) (pairT (pairT X Y) m))
ipra_subst actionData

def factorAt (G C s V : PTm n) :=
  qmul (scalarDet (cell G s (sndT V)) (sndT V)) (weightProduct (entry C s) V)
ipra_subst factorAt

def minorAt (X Y m s V : PTm n) :=
  scalarDet (minorMatrix (entry X s) (entry Y s) m V) (sndT V)
ipra_subst minorAt

def factorBody : PTm 2 :=
  let sv := fstT (var 1)
  let gc := fstT (sndT (var 1))
  factorAt (fstT gc) (sndT gc) (entry (fstT sv) (var 0)) (entry (sndT sv) (var 0))

def minorProductBody : PTm 2 :=
  let sv := fstT (var 1)
  let t := sndT (sndT (var 1))
  let xy := fstT t
  minorAt (fstT xy) (sndT xy) (sndT t) (entry (fstT sv) (var 0)) (entry (sndT sv) (var 0))

theorem factor_body_at (X Y G C m S V j : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody j (actionData X Y G C m S V) ≐
      factorAt G C (entry S j) (entry V j) := by
  ipra_eval [factorBody,actionData,subst_factorAt,subst_entry]

theorem minor_product_at (X Y G C m S V j : PTm n) :
    Γ ⊢[PRAAx] inst2 minorProductBody j (actionData X Y G C m S V) ≐
      minorAt X Y m (entry S j) (entry V j) := by
  ipra_eval [minorProductBody,actionData,subst_minorAt,subst_entry]

#print axioms factor_body_at
#print axioms minor_product_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
