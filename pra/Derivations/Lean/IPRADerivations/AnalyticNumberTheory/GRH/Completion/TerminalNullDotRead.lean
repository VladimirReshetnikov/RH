import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDot

/-! Passing to a field word only uses the live coordinates. At a live matrix index the coded dot product is independent of the ambient dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthCarryCoefficientSum (dotBody dotData dot_body_at carryDotSum)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProductDims subst_residueMatrixProductDims residue_matrix_product_dims_at)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pack_same (p d X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (same : Γ ⊢[PRAAx] agrees d X Y) :
    Γ ⊢[PRAAx] packResidueVector p d X ≐ packResidueVector p d Y := by
  refine word_ext hp (pack_residue_vector_lt p d X hp) (pack_residue_vector_lt p d Y hp) ?_
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have pos : Δ ⊢[PRAAx] le one (Syn.shift p) := (Order.shift_one_le hp).wk
  have r := same.allOpen.wk.impE hl
  simp only [Syn.shift,subst_packResidueVector,ConciseIPRA.PTm.subst_zero]
  exact (pack_residue_vector_at _ _ _ _ pos hl).eqTrans
    ((congrAp2 remF r (.eqRefl _)).eqTrans (pack_residue_vector_at _ _ _ _ pos hl).eqSymm)

theorem pack_zero_of_coordinates (p d X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (z : Γ ⊢[PRAAx] zeroCoordinates X d) :
    Γ ⊢[PRAAx] packResidueVector p d X ≐ zero := by
  refine word_ext hp (pack_residue_vector_lt p d X hp) (pw_one_le hp d) ?_
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have pos : Δ ⊢[PRAAx] le one (Syn.shift p) := (Order.shift_one_le hp).wk
  have r := z.allOpen.wk.impE hl
  simp only [Syn.shift,subst_packResidueVector,ConciseIPRA.PTm.subst_zero]
  exact (pack_residue_vector_at _ _ _ _ pos hl).eqTrans
    ((congrAp2 remF r (.eqRefl _)).eqTrans ((rem_zero _).eqTrans (coef_zero_word pos (var 0)).eqSymm))

theorem dot_dims (P C A B h k m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] agrees (width P) (cell (residueMatrixProductDims P C A B h k m) i j) (rowDot P C A B k i j) := by
  unfold agrees
  ipra_enter [hl] with [hi,hj] using [subst_cell,subst_residueMatrixProductDims,subst_rowDot,width]
  exact (residue_matrix_product_dims_at _ _ _ _ _ _ _ _ _ _ hi hj hl).eqTrans
    (dot_at _ _ _ _ _ _ _ _ hl).eqSymm

#print axioms pack_same
#print axioms pack_zero_of_coordinates
#print axioms dot_dims

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
