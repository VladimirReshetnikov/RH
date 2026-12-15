import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryClearance

/-! The selected shear clears a new evaluation wherever the pivot quotient exists. It keeps an older zero whenever either the target has no new contribution or the pivot itself vanishes on the older form. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (negative_quotient_zero)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthCarryCoefficientAction (monic_prescribed_pivot_dot_at_pivot
  monic_prescribed_pivot_dot_at_nonpivot)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix
  monic_fixed_carry_prefix_preserves_determinant)
open HeckeColengthCarryPrefixCells (fixed_carry_shear_pivot_cell_at fixed_carry_shear_nonpivot_cell_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices equalResidueMatricesDims)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct residue_matrix_product_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at negativeWord
  subst_negativeWord rowQuotient pivot_column_at)
open HeckeColengthPivotQuotient (findQuotient subst_findQuotient)
open HeckeColengthQuotientSearch (quotientBound)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_rect_assoc_at)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProductRect subst_residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthCarryClearance (monic_quotient_clearing_sum_at)
open HeckeColengthResidueAlgebra (subst_productVector product_vector_at)
open TerminalJetResidueProducts (zeroCoordinates product_coordinate_zero zero_coordinates_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem kill (q D F S g A h m k r i l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r h) (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k m)
    (away : Γ ⊢[PRAAx] neg (i ≐ r)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let V := value P C g A h m
    let g' := clear P C g A h m k r
    (Γ ⊢[PRAAx] lt (findQuotient P C (V r k) (V i k)) (quotientBound P)) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (value P C g' A h m i k) l ≐ zero) := by
  intro C P V g' hit hl
  exact (changed q D F S g A h m k r i k l hq hD hF hr hi hk away hl).eqTrans
    (monic_quotient_clearing_sum_at q D F S (V r k) (V i k) l hq hD hit hl)

theorem preserve (q D F S g A h m k r i j l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let V := value P C g A h m
    let g' := clear P C g A h m k r
    (Γ ⊢[PRAAx] zeroCoordinates (V i j) (width P)) →
    (Γ ⊢[PRAAx] zeroCoordinates (V i k) (width P) ⋎ zeroCoordinates (V r j) (width P)) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (value P C g' A h m i j) l ≐ zero) := by
  intro C P V g' old safe hl
  let Y := negativeWord P (findQuotient P C (V r k) (V i k))
  have hz := zero_coordinates_at _ _ _ old hl
  have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
  have product : Γ ⊢[PRAAx] zeroCoordinates Y (width P) ⋎ zeroCoordinates (V r j) (width P) :=
    .orE safe (.orI₁ (negative_quotient_zero P C _ _ pos.wk Prf.hyp0)) (.orI₂ Prf.hyp0)
  ipra_cases (eq_or_ne i r) as [same,away] with [hq,hD,hF,hr,hi,hj,hl,hz,product]
  · have pivotZero := (entry_congr (entry_congr
      (entry_congr (.eqRefl (residueMatrixProductRect P C g A h m)) same.eqSymm)
        (.eqRefl j)) (.eqRefl l)).eqTrans hz
    exact (kept q D F S g A h m k r i j l hq hD hF hr hi hj same hl).eqTrans
      ((congrAp2 remF pivotZero (.eqRefl _)).eqTrans (rem_zero _))
  · have term := (product_vector_at (modulus P) (productTable P C) (width P) Y (V r j) l hl).eqTrans
      (product_coordinate_zero _ _ _ _ _ _ product)
    exact (changed q D F S g A h m k r i j l hq hD hF hr hi hj away hl).eqTrans
      ((congrAp2 remF ((congrAdd hz term).eqTrans (add_zero zero)) (.eqRefl _)).eqTrans (rem_zero _))

#print axioms kill
#print axioms preserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
