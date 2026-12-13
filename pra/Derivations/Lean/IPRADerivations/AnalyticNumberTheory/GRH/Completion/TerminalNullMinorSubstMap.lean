import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstKey

/-! One value for every direction variable at its actual slot. X and Y
are indexed by site, G by site and height, C additionally by target
row. The common number m of source coordinates may be zero. -/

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

def data (X Y G C m : PTm n) := pairT (pairT X Y) (pairT (pairT G C) m)
ipra_subst data

def slotValue (X Y G C m s h k b : PTm n) :=
  qmul (cell (entry C s) h b)
    (scalarDot (entry X s) (newDirections (entry Y s) (cell G s h) m h) m b k)
ipra_subst slotValue

def decode (x y : PTm n) :=
  let p := fstT x
  let q := fstT (sndT x)
  let t := sndT y
  let u := sndT t
  slotValue (fstT p) (sndT p) (fstT q) (sndT q) (sndT (sndT x)) (fstT y)
    (fstT t) (fstT u) (sndT u)
ipra_subst decode

def valueBody : PTm 2 := decode (sndT (var 1)) (slotKey (fstT (var 1)) (var 0))

def assignment (X Y G C m Q N : PTm n) :=
  sequence valueBody (slotCount Q N) (pairT N (data X Y G C m))
ipra_subst assignment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
