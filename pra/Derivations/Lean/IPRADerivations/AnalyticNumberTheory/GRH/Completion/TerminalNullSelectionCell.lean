import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDotRead

/-! The residue matrix product builds each cell with exactly the packet
width. Agreement on its live coordinates therefore determines the code,
including when the product is taken with different outer dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_entry)
open HeckeColengthPackedMinor (width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims subst_residueMatrixProductDims)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueMatrixProduct (subst_matrixData subst_dotVector)
open private prodCellBody field matrixData dotVector from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def packedDot (P C A B k i j : PTm n) :=
  dotVector (width P) (matrixData P C A B k) i j
ipra_subst packedDot [subst_dotVector,subst_matrixData,width]

private theorem product_cell (P C A B h k m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (residueMatrixProductDims P C A B h k m) i j ≐ packedDot P C A B k i j := by
  unfold packedDot
  let x := matrixData P C A B k
  refine (table_lookup prodCellBody h m x i j hi hj).eqTrans ?_
  simp only [prodCellBody, field, subst_dotVector, width, subst_fstT, subst_sndT, subst_pairVectorField,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  dsimp only [x]
  ipra_congr (dotVector (width (var 0)) (var 1) (var 2) (var 3) : PTm 4)
    with [pairVectorField_eq 4 ![P,C,A,B,k] (.eqRefl _) 0, .eqRefl (matrixData P C A B k),
      .eqRefl i, .eqRefl j] using [subst_dotVector,matrixData]

theorem dot_dims_exact (P C A B h k m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (residueMatrixProductDims P C A B h k m) i j ≐ rowDot P C A B k i j :=
  (product_cell P C A B h k m i j hi hj).eqTrans
    (product_cell P C A B _ k _ i j (le_refl _) (le_refl _)).eqSymm

theorem dot_packed_eq (P C A B k i j Z : PTm n)
    (hz : ∃ (f : PTm 2) (x : PTm n), Z = sequence f (width P) x)
    (same : Γ ⊢[PRAAx] agrees (width P) (rowDot P C A B k i j) Z) :
    Γ ⊢[PRAAx] rowDot P C A B k i j ≐ Z := by
  have code := product_cell P C A B _ k _ i j (le_refl _) (le_refl _) (Γ := Γ)
  change Γ ⊢[PRAAx] rowDot P C A B k i j ≐ _ at code
  refine code.eqTrans (packed_vectors_eq_of_entries (width P) (packedDot P C A B k i j) Z ⟨_,_,rfl⟩ hz ?_)
  change Γ ⊢[PRAAx] agrees _ _ _
  ipra_eqSubsts (agrees (var 0) (var 1) (var 2) : Fm PTm 3) with [.eqRefl (width P), code, .eqRefl Z]
    from same

theorem dot_exact (P C A B k i j C' A' B' k' i' j' : PTm n)
    (same : Γ ⊢[PRAAx] agrees (width P) (rowDot P C A B k i j) (rowDot P C' A' B' k' i' j')) :
    Γ ⊢[PRAAx] rowDot P C A B k i j ≐ rowDot P C' A' B' k' i' j' := by
  have code := product_cell P C' A' B' _ k' _ i' j' (le_refl _) (le_refl _) (Γ := Γ)
  change Γ ⊢[PRAAx] rowDot P C' A' B' k' i' j' ≐ _ at code
  refine .eqTrans (dot_packed_eq P C A B k i j (packedDot P C' A' B' k' i' j') ⟨_,_,rfl⟩ ?_) code.eqSymm
  ipra_eqSubsts (agrees (var 0) (var 1) (var 2) : Fm PTm 3)
    with [.eqRefl (width P), .eqRefl (rowDot P C A B k i j), code] from same

#print axioms dot_dims_exact
#print axioms dot_packed_eq
#print axioms dot_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
