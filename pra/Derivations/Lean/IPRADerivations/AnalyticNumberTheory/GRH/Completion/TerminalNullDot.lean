import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairing

/-! Read a rectangular residue dot product one term at a time. The two outer dimensions only bound the requested indices. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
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

def rowDot (P C A B k i j : PTm n) :=
  cell (residueMatrixProductDims P C A B (succ i) k (succ j)) i j
ipra_subst rowDot [subst_cell,subst_residueMatrixProductDims]

def factor (P C A B i j k : PTm n) :=
  productVector (modulus P) (productTable P C) (width P) (cell A i k) (cell B k j)
ipra_subst factor [subst_productVector,subst_productTable,subst_cell,width,modulus]

theorem dot_at (P C A B k i j l : PTm n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (rowDot P C A B k i j) l ≐
      rem (carryDotSum P C A B k i j l) (modulus P) :=
  residue_matrix_product_dims_at P C A B _ k _ i j l (le_refl _) (le_refl _) hl

theorem dot_zero (P C A B i j : PTm n) :
    Γ ⊢[PRAAx] zeroCoordinates (rowDot P C A B zero i j) (width P) := by
  unfold zeroCoordinates
  ipra_enter [hl] using [subst_rowDot,width,subst_entry]
  exact (dot_at _ _ _ _ zero _ _ _ hl).eqTrans
    ((congrAp2 remF (sum_zero dotBody _) (.eqRefl _)).eqTrans (rem_zero _))

theorem dot_next (P C A B k i j l : PTm n) (pos : Γ ⊢[PRAAx] le one (modulus P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (rowDot P C A B (succ k) i j) l ≐
      entry (sumVector (modulus P) (width P) (rowDot P C A B k i j) (factor P C A B i j k)) l := by
  let x := dotData P C A B i j l
  have last : Γ ⊢[PRAAx] inst2 dotBody k x ≐ entry (factor P C A B i j k) l :=
    dot_body_at P C A B i j k l
  have first := dot_at P C A B k i j l hl
  have h := Common.pos_of_one_le pos
  refine (dot_at P C A B (succ k) i j l hl).eqTrans ?_
  refine (congrAp2 remF (sum_succ' dotBody k x) (.eqRefl _)).eqTrans ?_
  refine .eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm
  exact rem_add_congr h ((rem_rem' _ h).eqSymm.eqTrans (congrAp2 remF first.eqSymm (.eqRefl _)))
    (congrAp2 remF last (.eqRefl _))

#print axioms dot_at
#print axioms dot_zero
#print axioms dot_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
