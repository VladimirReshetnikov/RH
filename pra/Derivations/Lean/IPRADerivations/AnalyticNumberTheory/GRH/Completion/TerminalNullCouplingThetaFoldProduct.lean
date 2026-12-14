import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumFold

/-! Multiplication by a fixed residue vector commutes with finite summation
whenever the second summand program computes the products on the live interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAdd (sum_congr)
open HeckeColengthResidueAlgebra (subst_productVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalRowMultiplicity (digitRows)
open private multiply_packed_zero from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mul_empty (q F R S A : PTm n) :
    Γ ⊢[PRAAx] monicMul q F R S A (digitRows q F zero) ≐ digitRows q F zero := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_productVector]
  exact multiply_packed_zero _ _ _ _

theorem fold_product (f g : PTm 2) (q F R S A N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      monicMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] monicMul q F R S A (residueVectorSumFold f q F N x) ≐
      residueVectorSumFold g q F N y := by
  ipra_induct_upto N using [subst_monicMul,subst_residueVectorSumFold]
  · ipra_rw [residue_vector_sum_fold_zero f,residue_vector_sum_fold_zero g] using [subst_monicMul]
    exact mul_empty _ _ _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_monicMul,subst_residueVectorSumFold]
    ipra_scope i sh Δ shifting [q,F,R,S,A]
    ipra_rw [residue_vector_sum_fold_succ f,residue_vector_sum_fold_succ g] using [subst_monicMul]
    exact (mul_add_vec q' F' R' S' A' _ _ hq).eqTrans
      (sum_congr _ _ ih (h.allOpen.wk2.impE hi))

#print axioms fold_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
