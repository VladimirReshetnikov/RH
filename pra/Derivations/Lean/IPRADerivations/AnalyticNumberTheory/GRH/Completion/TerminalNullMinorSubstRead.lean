import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstMap

/-! Read a slot in the common vector before projecting its packed arguments. -/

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

theorem read_at (X Y G C m Q N s h k b : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k h)
    (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] entry (assignment X Y G C m Q N) (columnSlot N s h k b) ≐
      decode (data X Y G C m) (pairT s (pairT h (pairT k b))) := by
  unfold assignment
  refine (sequence_decode valueBody (x := pairT N (data X Y G C m))
    (column_slot_lt Q N s h k b hs hh hk hb)).eqTrans ?_
  simp only [valueBody,inst2,subst_decode,subst_slotKey,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have u := snd_pair (Γ := Γ) N (data X Y G C m)
  have v := fst_pair (Γ := Γ) N (data X Y G C m)
  have key := slot_key_at N s h k b hh hk hb
  have eq : Γ ⊢[PRAAx] slotKey (fstT (pairT N (data X Y G C m))) (columnSlot N s h k b) ≐
      slotKey N (columnSlot N s h k b) := by
    ipra_congr (slotKey (var 0) (var 1) : PTm 2) with [v,Prf.eqRefl (columnSlot N s h k b)]
      using [subst_slotKey]
  ipra_congr (decode (var 0) (var 1) : PTm 2) with [u,eq.eqTrans key] using [subst_decode]

#print axioms read_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
