import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayActionProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity

/-! Acting by an identity matrix or adding a multiple of the pivot
row preserves the full determinant code at any valid monic modulus.
The shear coefficients are arbitrary vectors in the original table. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix
  monic_fixed_carry_prefix_preserves_determinant)
open HeckeColengthCarryPrefixCells (fixed_carry_shear_pivot_cell_at fixed_carry_shear_nonpivot_cell_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at sum_congr product_vector_add_left)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_congr packed_vectors_eq_of_entries)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residueMatrixProductDims
  subst_residueMatrixProduct subst_residueMatrixProductDims)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity monic_residue_identity_left_at)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixCongruence
  (equalResidueMatrices equalResidueMatricesDims subst_equalResidueMatrices)
open TerminalJetResidueProducts (equalResidues)
open private equalResidueRow from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixCongruence

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem det_residue_congr (P C U A B h : PTm n) (pos : Γ ⊢[PRAAx] le one (modulus P))
    (same : Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) h A B) :
    Γ ⊢[PRAAx] det P C U A h ≐ det P C U B h := by
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [pos,same] using [subst_det,subst_equalResidueMatrices,width,modulus]
  exact residue_determinant_matrix_congr_at _ _ _ _ _ _ _ _ pos hl same

theorem monic_replay_det (q D F S U A B h r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hr : Γ ⊢[PRAAx] lt r h) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] det P C U (fixedCarryShearPrefix P C A B h r h) h ≐ det P C U A h := by
  intro C P
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  unfold P C
  ipra_enter [hl] with [hq,hD,hF,hr] using [subst_det,subst_fixedCarryShearPrefix,
    subst_rawPacketFromTensor,subst_monicProductWord,width,pw]
  exact monic_fixed_carry_prefix_preserves_determinant _ _ _ _ _ _ _ _ _ _ _ hq hD hF (le_refl _) hr hl

theorem monic_replay_action_step (q D F S U g B A h r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hr : Γ ⊢[PRAAx] lt r h) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let M := fixedCarryShearPrefix P C g B h r h
    Γ ⊢[PRAAx] det P C U (residueMatrixProduct P C M A h) h ≐
      det P C U (residueMatrixProduct P C g A h) h := by
  intro C P M
  have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
  exact (det_residue_congr _ _ _ _ _ _ pos (replay_product q D F S g B A h r hq hD hF hr)).eqTrans
    (monic_replay_det _ _ _ _ _ _ _ _ _ hq hD hF hr)

theorem monic_replay_action_start (q D F S U A h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] det P C U (residueMatrixProduct P C (residueIdentity P h) A h) h ≐ det P C U A h := by
  intro C P
  have pos := raw_packet_modulus_positive q D C S (le_trans Common.one_le_two hq)
  refine det_residue_congr P C U _ _ _ pos ?_
  unfold C at pos
  unfold equalResidueMatrices equalResidueMatricesDims equalResidueRow equalResidues P C
  ipra_enter [hi,hj,hl] with [hq,hD,hF,pos] using [subst_residueIdentity,subst_residueMatrixProduct,
    subst_monicProductWord,subst_rawPacketFromTensor,subst_cell,subst_entry,pw]
  exact rem_eq_of_eq_rem (Common.pos_of_one_le pos)
    (monic_residue_identity_left_at _ _ _ _ _ _ _ _ _ hq hD hF hi hj hl)

#print axioms det_residue_congr
#print axioms monic_replay_det
#print axioms monic_replay_action_step
#print axioms monic_replay_action_start

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
