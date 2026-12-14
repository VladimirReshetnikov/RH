import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwist
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueProductUnits
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar

/-! Split powers of a local parameter inside the packed monic quotient.
The defining word R need not give an irreducible polynomial. We keep the
power of p as a scalar acting separately on every output coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector productFold subst_productFold
  product_congr product_fold_zero product_fold_succ fold_length_congr packed_vectors_eq_of_entries)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)
open HeckeColengthResidueScalar (product_vector_scale_left scalar_vector_multiply monic_product_vector_scale_right)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monicPacket (q F R S : PTm n) :=
  rawPacketFromTensor q F (monicProductWord q F R) S
ipra_subst monicPacket [subst_rawPacketFromTensor,subst_monicProductWord]

def monicMul (q F R S A B : PTm n) :=
  let P := monicPacket q F R S
  productVector (modulus P) (productTable P (monicProductWord q F R)) (width P) A B
ipra_subst monicMul [subst_monicPacket,subst_productVector,subst_productTable,subst_monicProductWord]

def monicPower (q F R S X k : PTm n) :=
  let P := monicPacket q F R S
  productFold (var 1) (modulus P) (productTable P (monicProductWord q F R)) (width P) (unit P) k X
ipra_subst monicPower [subst_monicPacket,subst_productFold,subst_productTable,subst_monicProductWord,subst_unit]

theorem monic_power_zero (q F R S X : PTm n) :
    Γ ⊢[PRAAx] monicPower q F R S X zero ≐ unit (monicPacket q F R S) :=
  product_fold_zero (var 1) _ _ _ _ X

theorem monic_power_succ (q F R S X i : PTm n) :
    Γ ⊢[PRAAx] monicPower q F R S X (succ i) ≐ monicMul q F R S (monicPower q F R S X i) X :=
  product_fold_succ (var 1) _ _ _ _ i X

theorem monic_power_unit (q F R S X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicMul q F R S (unit (monicPacket q F R S)) (monicPower q F R S X i) ≐
      monicPower q F R S X i := by
  ipra_induct i using [subst_monicMul,subst_unit,subst_monicPacket,subst_monicPower]
  · ipra_rw [monic_power_zero] using [subst_monicMul]
    exact monic_residue_unit_square q F R S hq hF hR
  · ipra_step [ih] with [hq,hF,hR] using [subst_monicMul,subst_unit,subst_monicPacket,subst_monicPower]
    ipra_scope j sh Δ shifting [q,F,R,S,X]
    ipra_rw [monic_power_succ] using [subst_monicMul]
    exact (monic_raw_residue_tensor_assoc q' F' R' S' _ _ _ hq hF hR).eqSymm.eqTrans
      (product_congr _ _ _ ih (.eqRefl _))

theorem monic_power_add (q F R S X i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicPower q F R S X (i+j) ≐
      monicMul q F R S (monicPower q F R S X i) (monicPower q F R S X j) := by
  ipra_induct j using [subst_monicPower,subst_monicMul]
  · ipra_rw [add_zero,monic_power_zero] using [subst_monicPower,subst_monicMul]
    exact (monic_power_unit _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (monic_raw_product_vector_comm q F R S _ _ (le_trans Common.one_le_two hq) hF)
  · ipra_step [ih] with [hq,hF,hR] using [subst_monicPower,subst_monicMul]
    ipra_scope v sh Δ shifting [q,F,R,S]
    ipra_rw [add_succ,monic_power_succ,monic_power_succ,ih] using [subst_monicPower,subst_monicMul]
    exact monic_raw_residue_tensor_assoc q' F' R' S' _ _ _ hq hF hR

theorem monic_scalar_left (q F R S c A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicMul q F R S (scalarVector q F c A) B ≐
      scalarVector q F c (monicMul q F R S A B) := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_scalarVector,subst_productVector]
  exact product_vector_scale_left _ _ _ _ _ _ hq

private theorem scalar_unit_one (P : PTm n) (hq : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] scalarVector (modulus P) (width P) one (unit P) ≐ unit P := by
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_entry,subst_scalarVector,subst_unit,width,modulus]
  ipra_scope l sh Δ shifting [P]
  have red := residue_word_vector_at (modulus P') (width P') (unitWord P') l hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  exact (congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans
    ((rem_eq_of_eq_rem (Common.pos_of_one_le hq) red).eqTrans red.eqSymm)

theorem monic_scalar_right (q F R S c A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] monicMul q F R S A (scalarVector q F c B) ≐
      scalarVector q F c (monicMul q F R S A B) := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  have e := monic_product_vector_scale_right q F R S c A B hq hF
  dsimp only at e
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] at e using [subst_scalarVector,subst_productVector]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_scalarVector,subst_productVector]
  exact e

/-- Iterate the defining relation at multiples of its degree. -/
theorem monic_power_blocks (q F R S p D X U k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U) :
    Γ ⊢[PRAAx] monicPower q F R S X (D*k) ≐ scalarVector q F (pw p k) (monicPower q F R S U k) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct k using [subst_monicPower,subst_scalarVector]
  · ipra_rw [mul_zero,pw_zero,monic_power_zero,monic_power_zero] using [subst_monicPower,subst_scalarVector]
    let C := monicProductWord q F R
    have e := scalar_unit_one (monicPacket q F R S) (raw_packet_modulus_positive q F C S pos)
    have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F C S
    unfold monicPacket at e
    ipra_rw [fields.andE₁,fields.andE₂.andE₁] at e using [subst_scalarVector,subst_unit]
    exact e.eqSymm
  · ipra_step [ih] with [hq,hF,hR,root,pos] using [subst_monicPower,subst_scalarVector]
    ipra_rw [mul_succ,monic_power_add _ _ _ _ _ _ _ hq hF hR,ih,root,monic_power_succ,pw_succ]
      using [subst_monicPower,subst_monicMul,subst_scalarVector]
    ipra_rw [monic_scalar_left _ _ _ _ _ _ _ pos,monic_scalar_right _ _ _ _ _ _ _ pos hF]
      using [subst_monicMul,subst_scalarVector]
    exact scalar_vector_multiply _ _ _ _ _ pos

/-- Twisting splits the numerator into a scalar p-power and the product
of the corresponding power of U with the residual power of X. -/
theorem twist_power (q F R S p D d L X U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U) :
    Γ ⊢[PRAAx] monicMul q F R S (monicPower q F R S X (twistHeight D))
        (monicPower q F R S X (rootHeight p D d L)) ≐
      scalarVector q F (pw p (rootOrder p D d L)) (monicMul q F R S
        (monicPower q F R S U (rootOrder p D d L)) (monicPower q F R S X (tailHeight p D d L))) := by
  refine (monic_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (fold_length_congr (var 1) _ _ _ _ X (twist_split p D d L hD)).eqTrans ?_
  refine (monic_power_add q F R S X _ _ hq hF hR).eqTrans ?_
  exact (product_congr _ _ _ (monic_power_blocks q F R S p D X U _ hq hF hR root) (.eqRefl _)).eqTrans
    (monic_scalar_left q F R S _ _ _ (le_trans Common.one_le_two hq))

#print axioms monic_power_zero
#print axioms monic_power_succ
#print axioms monic_power_unit
#print axioms monic_power_add
#print axioms monic_scalar_left
#print axioms monic_scalar_right
#print axioms monic_power_blocks
#print axioms twist_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
