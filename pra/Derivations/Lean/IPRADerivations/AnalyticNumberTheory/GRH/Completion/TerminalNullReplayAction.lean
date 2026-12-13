import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayActionDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackLiftMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDeterminant

/-! Replaying elementary shears at precision p^(H+1) preserves the
determinant of every right operand. The input B can be the pivot
matrix from the field computation, without recomputing any entry. -/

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
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueIdentityDeterminant (monic_residue_identity_det_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem replay_action_start (p F S H A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftDet p F S H
      (liftMatrix p F S H (residueIdentity (liftPacket p F S H) h) A h h h) h ≐
      liftDet p F S H A h := by
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  exact monic_replay_action_start _ _ (prescribedMonicWord p (succ H) F) S _ _ _ hq hF
    (lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq))

theorem replay_action_step (p F S H g B A h r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hr : Γ ⊢[PRAAx] lt r h) :
    Γ ⊢[PRAAx] liftDet p F S H
      (liftMatrix p F S H
        (fixedCarryShearPrefix (liftPacket p F S H) (liftTensor p F H) g B h r h) A h h h) h ≐
      liftDet p F S H (liftMatrix p F S H g A h h h) h := by
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  exact monic_replay_action_step _ _ (prescribedMonicWord p (succ H) F) S _ _ _ _ _ _ hq hF
    (lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)) hr

theorem replay_det_start (p F S H h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftDet p F S H (residueIdentity (liftPacket p F S H) h) h ≐
      unit (liftPacket p F S H) := by
  refine packed_vectors_eq_of_entries (width (liftPacket p F S H)) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hF] using [Fermat.subst_prime,subst_liftDet,subst_liftPacket,subst_unit,
    subst_residueIdentity,width]
  ipra_scope l sh Δ shifting [p,F,S,H,h]
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H'))
  exact monic_residue_identity_det_at _ _ (prescribedMonicWord p' (succ H') F') S' h' l hq hF
    (lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)) hl

theorem replay_det_step (p F S H g B h r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hr : Γ ⊢[PRAAx] lt r h) :
    Γ ⊢[PRAAx] liftDet p F S H
      (fixedCarryShearPrefix (liftPacket p F S H) (liftTensor p F H) g B h r h) h ≐
      liftDet p F S H g h := by
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  exact monic_replay_det _ _ (prescribedMonicWord p (succ H) F) S _ _ _ _ _ hq hF
    (lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)) hr

#print axioms replay_action_start
#print axioms replay_action_step
#print axioms replay_det_start
#print axioms replay_det_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
