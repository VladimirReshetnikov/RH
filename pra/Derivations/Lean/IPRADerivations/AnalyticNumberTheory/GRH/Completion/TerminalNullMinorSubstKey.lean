import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstKernel

/-! Decode the common slot address into site, height, direction and
row. The same inverse applies to every column sharing that address. -/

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

def slotKey (N i : PTm n) :=
  let a := quo i N
  let d := quo a N
  pairT (quo d N) (pairT (rem d N) (pairT (rem a N) (rem i N)))
ipra_subst slotKey [quo,rem,subst_ap2]

theorem slot_key_at (N s h k b : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] slotKey N (columnSlot N s h k b) ≐ pairT s (pairT h (pairT k b)) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ b) hb)
  have kl := lt_of_lt_of_le hk (le_of_lt hh)
  have a := pair_fst (i := (s*N+h)*N+k) pos hb
  have d := (congrAp2 quoF a (.eqRefl _)).eqTrans (pair_fst pos kl)
  exact congrPairT ((congrAp2 quoF d (.eqRefl _)).eqTrans (pair_fst pos hh))
    (congrPairT ((congrAp2 remF d (.eqRefl _)).eqTrans (pair_snd pos hh))
      (congrPairT ((congrAp2 remF a (.eqRefl _)).eqTrans (pair_snd pos kl)) (pair_snd pos hb)))

#print axioms slot_key_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
