import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack

/-! # Prescribing the power of a monic packet generator

To impose X^F = B, take the lower word of the modulus to be the
coefficientwise negative of the packed residues of B. The generator
then returns the reduction of B, including for an arbitrary input code. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generatorRelation (q F B : PTm n) := pneg q (F+F) (packResidueVector q F B)
@[simp] theorem subst_generatorRelation {m : ℕ} (σ : Fin n → PTm m) (q F B : PTm n) :
    Syn.subst σ (generatorRelation q F B) =
      generatorRelation (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ B) := by
  simp only [generatorRelation,pneg,psmul,subst_four,PTm.subst_add,PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,subst_packResidueVector]

theorem generator_relation_lt (q F B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (generatorRelation q F B) (pw q F) :=
  pneg_low hq (pack_residue_vector_lt _ _ _ hq) (le_add_right F F)

private theorem negate_twice (q N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] lt A (pw q N)) :
    Γ ⊢[PRAAx] pneg q N (pneg q N A) ≐ A := by
  have reduced := pneg_lt q N hq (pneg q N A)
  refine (padd_zero_right q N hq reduced).eqSymm.eqTrans ((padd_comm _ _ hq _ _).eqTrans ?_)
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (padd_neg q N hq A).eqSymm (.eqRefl _)).eqTrans ?_
  refine (padd_assoc _ _ hq _ _ _).eqTrans ?_
  exact (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (padd_neg _ _ hq _)).eqTrans
    (padd_zero_right _ _ hq ha)

theorem decode_packed_vector (q F B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] residueWordVector q F (packResidueVector q F B) ≐ scalarVector q F one B := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hq] using
    [residueWordVector,subst_digitRows,subst_packResidueVector,subst_entry,subst_scalarVector]
  exact (residue_word_vector_at _ _ _ _ hj).eqTrans
    ((pack_residue_vector_at _ _ _ _ hq hj).eqTrans (project_at _ _ _ _ hj).eqSymm)

theorem generator_vector (q F S B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) :
    Γ ⊢[PRAAx] generatorPower q F (generatorRelation q F B) S F ≐ scalarVector q F one B := by
  have pos := le_trans Common.one_le_two hq
  have bound := lt_of_lt_of_le (pack_residue_vector_lt q F B pos)
    (pw_le_pw_exp pos (le_add_right F F))
  have eq := negate_twice _ _ _ pos bound
  refine (generator_relation _ _ _ _ hq hF (generator_relation_lt _ _ _ pos)).eqTrans ?_
  unfold generatorRelation
  ipra_rw [eq] using [residueWordVector,subst_digitRows]
  exact decode_packed_vector _ _ _ pos

#print axioms subst_generatorRelation
#print axioms generator_relation_lt
#print axioms decode_packed_vector
#print axioms generator_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
