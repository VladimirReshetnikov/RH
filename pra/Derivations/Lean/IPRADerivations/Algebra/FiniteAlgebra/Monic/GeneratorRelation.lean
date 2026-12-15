import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicResidueRepack
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection
import IPRADerivations.Algebra.PolynomialWords.DivUnique
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Prescribing the power of a monic packet generator

To impose X^F = B, take the lower word of the modulus to be the
coefficientwise negative of the packed residues of B. The generator
then returns the reduction of B, including for an arbitrary input code. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_sub' dvd_trans')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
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

theorem decode_packed_vector (q F B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] residueWordVector q F (packResidueVector q F B) ≐ scalarVector q F one B := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [hq] using
    [residueWordVector,subst_digitRows,subst_packResidueVector,subst_entry,subst_scalarVector]
  exact (residue_word_vector_at _ _ _ _ hj).eqTrans
    ((pack_residue_vector_at _ _ _ _ hq hj).eqTrans (project_at _ _ _ _ hj).eqSymm)

theorem decode_generator_relation (q F B : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] residueWordVector q F (pneg q (F+F) (generatorRelation q F B)) ≐
      scalarVector q F one B := by
  have bound := lt_of_lt_of_le (pack_residue_vector_lt q F B pos)
    (pw_le_pw_exp pos (le_add_right F F))
  unfold generatorRelation
  ipra_rw [pneg_neg _ _ _ pos bound] using [residueWordVector,subst_digitRows]
  exact decode_packed_vector _ _ _ pos

theorem relation_low_at (q p D R U j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd p q)
    (eq : Γ ⊢[PRAAx] residueWordVector q D (pneg q (D+D) R) ≐ scalarVector q D p U)
    (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] dvd p (coef q R j) := by
  have pos := Common.pos_of_one_le hp
  have big := Common.pos_of_one_le hq
  have row : Γ ⊢[PRAAx] coef q (pneg q (D+D) R) j ≐ rem (p * entry U j) q :=
    (residue_word_vector_at _ _ _ _ hj).eqSymm.eqTrans
      ((entry_congr eq (.eqRefl j)).eqTrans (scalar_vector_at _ _ _ _ _ hj))
  have sum : Γ ⊢[PRAAx] dvd q (coef q R j + coef q (pneg q (D+D) R) j) :=
    (padd_coef q (D+D) _ _ hq (lt_of_lt_of_le hj (le_add_right _ _))).eqSymm.eqTrans
      ((coef_congr (.eqRefl q) (padd_neg _ _ hq R) (.eqRefl j)).eqTrans (coef_zero_word hq j))
  refine dvd_sub' pos (dvd_trans' pos big div sum) ?_
  refine (congrAp2 remF row (.eqRefl p)).eqTrans ?_
  exact (Division.rem_rem_of_mul pos big (eq_of_dvd' pos div)).eqTrans (dvd_of_eq' pos (.eqRefl _))

#print axioms subst_generatorRelation
#print axioms generator_relation_lt
#print axioms decode_packed_vector
#print axioms decode_generator_relation
#print axioms relation_low_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
  (generatorRelation subst_generatorRelation generator_relation_lt decode_packed_vector
   decode_generator_relation relation_low_at)

end LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
