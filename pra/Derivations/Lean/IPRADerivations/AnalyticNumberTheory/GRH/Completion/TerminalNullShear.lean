import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryCoefficientDeterminant
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics

/-! A shear about an arbitrary prescribed pivot preserves the residue determinant. The pivot can therefore depend on row weights as well as the current evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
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

open TerminalJetResidueProducts (equalResidues)
open private equalResidueRow from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixCongruence

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shear (P C Z r g h : PTm n) := residueMatrixProduct P C (pivotMatrix P C Z one r h) g h
ipra_subst shear [subst_residueMatrixProduct,subst_pivotMatrix]

def det (P C U g h : PTm n) :=
  residueDeterminant (modulus P) (productTable P C) (width P) U g h
ipra_subst det [subst_residueDeterminant,subst_productTable,modulus,width]

theorem shear_at (q D F S Z r g h i j l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := pivotMatrix P C Z one r h
    let B := fixedCarryShearPrefix P C g M h r h
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (shear P C Z r g h) i j) l ≐ rem (entry (cell B i j) l) (modulus P)) := by
  intro C P M B hl
  refine (residue_matrix_product_at P C M g h i j l hi hj hl).eqTrans ?_
  ipra_cases (eq_or_ne i r) as [same,away] with [hq,hD,hF,hr,hi,hj,hl]
  · have read := (entry_congr (entry_congr (.eqRefl B) same) (.eqRefl j)).eqTrans
      (fixed_carry_shear_pivot_cell_at P C g M h r j hr hj)
    exact (monic_prescribed_pivot_dot_at_pivot q D F S Z g one h r i j l hq hD hF hi hr hl same).eqTrans
      (congrAp2 remF ((one_mul _).eqTrans (entry_congr read.eqSymm (.eqRefl l))) (.eqRefl _))
  · have read := fixed_carry_shear_nonpivot_cell_at P C g M h r i j hr hi hj away
    have e := (entry_congr read (.eqRefl l)).eqTrans (sum_vector_at _ _ _ _ _ hl)
    have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
    exact (monic_prescribed_pivot_dot_at_nonpivot q D F S Z g one h r i j l hq hD hF hi hr hl away).eqTrans
      ((rem_rem' _ (Common.pos_of_one_le pos)).eqSymm.eqTrans (congrAp2 remF e.eqSymm (.eqRefl _)))

theorem shear_det (q D F S U Z r g h l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r h) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (det P C U (shear P C Z r g h) h) l ≐ entry (det P C U g h) l) := by
  intro C P hl
  let M := pivotMatrix P C Z one r h
  let B := fixedCarryShearPrefix P C g M h r h
  have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
  have same : Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) h (shear P C Z r g h) B := by
    unfold C at pos
    unfold equalResidueMatrices equalResidueMatricesDims equalResidueRow equalResidues B M P C
    ipra_enter [hi,hj,hk] with [hq,hD,hF,hr,pos] using [subst_shear,subst_cell,subst_entry,
      subst_monicProductWord,subst_rawPacketFromTensor,subst_pivotMatrix,subst_fixedCarryShearPrefix]
    refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_rem' _ (Common.pos_of_one_le pos))
    exact shear_at _ _ _ _ _ _ _ _ _ _ _ hq hD hF hr hi hj hk
  exact (residue_determinant_matrix_congr_at (modulus P) (productTable P C) (width P) U
    (shear P C Z r g h) B h l pos hl same).eqTrans
    (monic_fixed_carry_prefix_preserves_determinant q D F S U g M h r h l hq hD hF (le_refl h) hr hl)

#print axioms shear_at
#print axioms shear_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
