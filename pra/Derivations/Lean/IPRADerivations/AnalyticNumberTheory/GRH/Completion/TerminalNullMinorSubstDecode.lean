import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstMap

/-! Read the site data and decoded indices in the common evaluation vector. -/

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

theorem decode_at (X Y G C m s h k b : PTm n) :
    Γ ⊢[PRAAx] decode (data X Y G C m) (pairT s (pairT h (pairT k b))) ≐
      slotValue X Y G C m s h k b := by
  unfold decode data
  have x := fst_pair (Γ := Γ) (pairT X Y) (pairT (pairT G C) m)
  have y := snd_pair (Γ := Γ) (pairT X Y) (pairT (pairT G C) m)
  have p := fst_pair (Γ := Γ) s (pairT h (pairT k b))
  have q := snd_pair (Γ := Γ) s (pairT h (pairT k b))
  ipra_congr (slotValue (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8) : PTm 9) with
    [x.fstE,x.sndE,y.fstE.fstE,y.fstE.sndE,y.sndE,p,q.fstE,q.sndE.fstE,q.sndE.sndE]
    using [subst_slotValue]

#print axioms decode_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
