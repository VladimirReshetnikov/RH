import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullShear
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryClearance

/-! Compute the action of a prescribed shear on a rectangular family of linear forms. The number of constraints is independent of the row dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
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

def value (P C g A h m i j : PTm n) := cell (residueMatrixProductRect P C g A h m) i j
def form (P C g A h m k : PTm n) := sourceColumn (residueMatrixProductRect P C g A h m) h k
def clear (P C g A h m k r : PTm n) := shear P C (form P C g A h m k) r g h
ipra_subst value [subst_cell,subst_residueMatrixProductRect]
ipra_subst form [subst_sourceColumn,subst_residueMatrixProductRect]
ipra_subst clear [subst_shear,subst_form]

theorem form_at (P C g A h m k i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (form P C g A h m k) i ≐ value P C g A h m i k :=
  source_column_at _ _ _ _ hi

variable (q D F S g A h m k r i j l : PTm n)
  (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
  (hr : Γ ⊢[PRAAx] lt r h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m)

include hq hD hF hr hi hj

theorem kept (same : Γ ⊢[PRAAx] i ≐ r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let V := value P C g A h m
    let g' := clear P C g A h m k r
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (value P C g' A h m i j) l ≐ rem (entry (V r j) l) (modulus P)) := by
  intro C P V g' hl
  let Z := form P C g A h m k
  let M := pivotMatrix P C Z one r h
  exact (monic_residue_matrix_product_rect_assoc_at q D F S M g A h m i j l hq hD hF hi hj hl).eqTrans
    ((residue_matrix_product_rect_at P C M _ h m i j l hi hj hl).eqTrans
      ((monic_prescribed_pivot_dot_at_pivot q D F S Z _ one h r i j l hq hD hF hi hr hl same).eqTrans
        (congrAp2 remF (one_mul _) (.eqRefl _))))

theorem changed (away : Γ ⊢[PRAAx] neg (i ≐ r)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let V := value P C g A h m
    let g' := clear P C g A h m k r
    let Y := negativeWord P (findQuotient P C (V r k) (V i k))
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (value P C g' A h m i j) l ≐ rem (entry (V i j) l +
      entry (productVector (modulus P) (productTable P C) (width P) Y (V r j)) l) (modulus P)) := by
  intro C P V g' Y hl
  let Z := form P C g A h m k
  let M := pivotMatrix P C Z one r h
  have col : Γ ⊢[PRAAx] cell M i r ≐ Y := by
    refine (pivot_column_at P C Z one r h i hr hi away).eqTrans ?_
    unfold rowQuotient Z Y V
    ipra_congr (negativeWord (var 0) (findQuotient (var 0) (var 1) (var 2) (var 3)) : PTm 4)
      with [.eqRefl P,.eqRefl C,form_at P C g A h m k r hr,form_at P C g A h m k i hi]
      using [subst_negativeWord,subst_findQuotient]
  refine (monic_residue_matrix_product_rect_assoc_at q D F S M g A h m i j l hq hD hF hi hj hl).eqTrans
    ((residue_matrix_product_rect_at P C M _ h m i j l hi hj hl).eqTrans
      ((monic_prescribed_pivot_dot_at_nonpivot q D F S Z _ one h r i j l hq hD hF hi hr hl away).eqTrans ?_))
  refine congrAp2 remF (congrAdd (.eqRefl _) (entry_congr ?_ (.eqRefl l))) (.eqRefl _)
  change Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (cell M i r) (V r j) ≐
    productVector (modulus P) (productTable P C) (width P) Y (V r j)
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl (modulus P),.eqRefl (productTable P C),.eqRefl (width P),col,.eqRefl (V r j)]
    using [subst_productVector]

#print axioms form_at
#print axioms kept
#print axioms changed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
