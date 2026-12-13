import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDotTable

/-! The vanishing test on the computed frame is a statement about the new directions. Reassociate the actual matrix products before passing to field words. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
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
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_dims_assoc_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frame (p D S Y h L B : PTm n) :=
  commonBasis p D S (formTable (packet p D S) Y h L) h L B
ipra_subst frame [subst_commonBasis,subst_formTable,subst_packet]

def newRows (p D S U R h m L B : PTm n) :=
  let Y := matrix p D S U R h m L
  matrix p D S (frame p D S Y h L B) U h h m
ipra_subst newRows [subst_matrix,subst_frame]

theorem change_dot (p D S g U R h m L i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] fieldDot p D S (matrix p D S g U h h m) R m i u ≐
      fieldCell p D (matrix p D S g (matrix p D S U R h m L) h h L) i u := by
  refine (field_matrix p D S _ _ h m L _ _ hp hi hu).eqSymm.eqTrans ?_
  refine same_width S _ _ hp ?_
  unfold agrees
  ipra_enter [hl] with [hp,hD,hi,hu] using [Fermat.subst_prime,subst_matrix,subst_packet,subst_cell,width]
  ipra_scope l sh Δ shifting [p,D,S,g,U,R,h,m,L,i,u]
  exact monic_residue_matrix_product_dims_assoc_at _ D' (polynomial p' D') S' g' U' R'
    h' h' m' L' i' u' l (big hp) hD (fits D' hp) hi hu hl

theorem changed_zero (p D S U R h m L B i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u L)
    (z : Γ ⊢[PRAAx] pairingNull p D S (matrix p D S U R h m L) h L B i u) :
    Γ ⊢[PRAAx] fieldDot p D S (newRows p D S U R h m L B) R m i u ≐ zero := by
  let Y := matrix p D S U R h m L
  let g := frame p D S Y h L B
  exact (change_dot p D S g U R h m L i u hp hD hi hu).eqTrans
    (field_column_zero p D S g Y h L i u hp hi hu z)

#print axioms change_dot
#print axioms changed_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
