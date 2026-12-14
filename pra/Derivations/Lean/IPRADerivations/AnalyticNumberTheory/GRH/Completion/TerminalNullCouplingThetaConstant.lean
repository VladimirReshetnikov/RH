import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPrefixProduct

/-! A series supported in degree zero acts on every coefficient by multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open RationalArithmetic (select subst_select select_zero select_one)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAdd (sum_congr)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantData (q F X : PTm n) := pairT q (pairT F X)
ipra_subst constantData

def constantBody : PTm 2 :=
  let y := sndT (var 1)
  select (sg (var 0)) (sndT y) (digitRows (fstT (var 1)) (fstT y) zero)

private theorem constant_at (q F X i : PTm n) :
    Γ ⊢[PRAAx] inst2 constantBody i (constantData q F X) ≐ select (sg i) X (digitRows q F zero) := by
  ipra_eval [constantBody,constantData,subst_digitRows,subst_select,sg]

theorem constant_zero (q F X : PTm n) :
    Γ ⊢[PRAAx] inst2 constantBody zero (constantData q F X) ≐ X :=
  (constant_at _ _ _ _).eqTrans (select_zero _ _ _ sg_zero)

theorem constant_succ (q F X i : PTm n) :
    Γ ⊢[PRAAx] inst2 constantBody (succ i) (constantData q F X) ≐ digitRows q F zero :=
  (constant_at _ _ _ _).eqTrans (select_one _ _ _ (sg_succ i))

private theorem raw_empty_left (q T F A : PTm n) :
    Γ ⊢[PRAAx] productVector q T F (digitRows q F zero) A ≐ digitRows q F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_productVector,subst_digitRows]
  ipra_scope l sh Δ shifting [q,T,F,A]
  have z := packed_zero_coordinates (Γ := Δ) q' F'
  have left := product_vector_zero q' T' F' (digitRows q' F' zero) A' (.orI₁ z)
  exact (zero_coordinates_at _ _ _ left hl).eqTrans (zero_coordinates_at _ _ _ z hl).eqSymm

theorem empty_left_product (q F R S A : PTm n) :
    Γ ⊢[PRAAx] monicMul q F R S (digitRows q F zero) A ≐ digitRows q F zero := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_productVector]
  exact raw_empty_left _ _ _ _

private theorem constant_prefix (g : PTm 2) (q F R S X y m N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] residueVectorSumFold (crossBody constantBody g) q F (succ N)
      (crossData q F R S (constantData q F X) y m) ≐ monicMul q F R S X (inst2 g m y) := by
  ipra_induct N using [subst_residueVectorSumFold,subst_crossData,subst_constantData,
    subst_monicMul,subst_inst2]
  · refine (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ (residue_vector_sum_fold_zero _ _ _ _) (cross_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    refine (zero_add_product _ _ _ _ _ _ hq).eqTrans ?_
    exact mul_pair_congr _ _ _ _ (constant_zero _ _ _) (congrInst2 _ (monus_zero _) (.eqRefl _))
  · ipra_step [ih] with [hq] using [subst_residueVectorSumFold,subst_crossData,subst_constantData,
      subst_monicMul,subst_inst2]
    ipra_scope i sh Δ shifting [q,F,R,S,X,y,m]
    have tail := (cross_at (Γ := Δ) constantBody g q' F' R' S' (constantData q' F' X') y' m' (succ i)).eqTrans
      ((mul_pair_congr _ _ _ _ (constant_succ _ _ _ _) (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))
    refine (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ((sum_congr _ _ ih tail).eqTrans ?_)
    exact (add_comm_vec _ _ _ _).eqTrans (zero_add_product _ _ _ _ _ _ hq)

theorem cauchy_constant (g : PTm 2) (q F R S X y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] cauchy constantBody g q F R S (constantData q F X) y m ≐
      monicMul q F R S X (inst2 g m y) :=
  constant_prefix g q F R S X y m m hq

#print axioms subst_constantData
#print axioms constant_zero
#print axioms constant_succ
#print axioms empty_left_product
#print axioms cauchy_constant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
