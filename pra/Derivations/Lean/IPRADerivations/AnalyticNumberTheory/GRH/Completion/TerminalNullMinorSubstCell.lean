import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstRead
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianLabelEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstKey
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstDecode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstProduct

/-! Substitute the common direction vector into the matrix of slot
labels. Each entry equals the corresponding scaled product cell. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directionMatrix (X Y G C m Q N s V : PTm n) :=
  evaluation (assignment X Y G C m Q N) (slotMatrix N s V) (sndT V)
ipra_subst directionMatrix

def selectedProduct (X Y G m s V : PTm n) :=
  let h := sndT V
  matrixProduct (minorMatrix (entry X s) (entry Y s) m V)
    (transpose (cell G s h) h h) h
ipra_subst selectedProduct

theorem direction_cell (X Y G C m Q N s V i k : PTm n)
    (hr : Γ ⊢[PRAAx] slotRecord Q N s V)
    (hi : Γ ⊢[PRAAx] lt i (sndT V)) (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    Γ ⊢[PRAAx] cell (directionMatrix X Y G C m Q N s V) i k ≐
      qmul (inst2 weightBody i (pairT (entry C s) V)) (cell (selectedProduct X Y G m s V) i k) := by
  have hb : Γ ⊢[PRAAx] lt (entry (fstT V) i) N := by
    ipra_elim hr.andE₂.andE₂ at i with [hi] using [labelRange,subst_entry]
  refine (evaluation_at (assignment X Y G C m Q N) (slotMatrix N s V) (sndT V) i k hi hk).eqTrans ?_
  refine (entry_congr (.eqRefl _) (slot_cell N s V i k hi hk)).eqTrans ?_
  refine (read_at X Y G C m Q N s (sndT V) k (entry (fstT V) i)
    hr.andE₁ hr.andE₂.andE₁ hk hb).eqTrans ?_
  refine (decode_at X Y G C m s (sndT V) k (entry (fstT V) i)).eqTrans ?_
  exact qmul_congr (weight_at (entry C s) V i).eqSymm
    (direction_product (entry X s) (entry Y s) (cell G s (sndT V)) m V i k hi hk)

#print axioms direction_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
