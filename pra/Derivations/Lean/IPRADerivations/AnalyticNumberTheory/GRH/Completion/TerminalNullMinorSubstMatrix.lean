import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstKernel

/-! A source column minor reads the target row from the filling, then
contracts the source index with the original directions. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minorBody : PTm 3 :=
  let x := var 2
  let y := sndT x
  let t := sndT y
  scalarDot (fstT x) (fstT y) (fstT t) (entry (sndT t) (var 0)) (var 1)

def minorMatrix (X Y m V : PTm n) :=
  table minorBody (sndT V) (sndT V) (pairT X (pairT Y (pairT m (fstT V))))
ipra_subst minorMatrix

theorem minor_cell (X Y m V i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (sndT V)) (hj : Γ ⊢[PRAAx] lt j (sndT V)) :
    Γ ⊢[PRAAx] cell (minorMatrix X Y m V) i j ≐ scalarDot X Y m (entry (fstT V) i) j := by
  refine (table_lookup minorBody _ _ _ _ _ hi hj).eqTrans ?_
  simp only [minorBody,subst_scalarDot,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  exact GaussianRationalMatrixFiniteSums.scalar_dot_congr (fst_pair _ _) (snd_pair _ _).fstE
    (snd_pair _ _).sndE.fstE (entry_congr (snd_pair _ _).sndE.sndE (.eqRefl _)) (.eqRefl _)

#print axioms minor_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
