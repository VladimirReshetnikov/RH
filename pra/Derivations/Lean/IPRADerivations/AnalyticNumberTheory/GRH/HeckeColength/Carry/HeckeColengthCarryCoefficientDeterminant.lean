import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct

/-! The original carrying coefficients scale the determinant on any target operand. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCarryCoefficientAction (monic_fixed_carry_matrix_action_at)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix subst_carryColumn
  monic_fixed_carry_prefix_preserves_determinant)
open HeckeColengthCarryScale (scaleResidueRow subst_scaleResidueRow monic_scaled_residue_row_determinant_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width subst_augmentedCell)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot carryColumn)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct residue_matrix_product_at)
open HeckeColengthResidueMatrixRelation (shiftThree matrixEntryContext matrix_entry_hyp matrix_entry_row_bound
  matrix_entry_column_bound matrix_entry_digit_bound equal_residue_matrices_intro)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem fixed_carry_product_residues (q D F S A X a n c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let B := fixedCarryShearPrefix P C X M n p n
    let G := scaleResidueRow P C B (scaledUnit P a) n p
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) n (residueMatrixProduct P C M X n) G) := by
  dsimp only; intro hp
  have hq' := hq.shift.shift.shift; have hD' := hD.shift.shift.shift
  have hF' := hF.shift.shift.shift; have hp' := hp.shift.shift.shift
  refine .allI (.impI (.allI (.impI (.allI (.impI ?_)))))
  simp [Fm.shift, Syn.shift] at hq' hD' hF' hp' ⊢
  exact congrAp2 remF
    ((residue_matrix_product_at _ _ _ _ _ _ _ _ Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0).eqTrans
      (monic_fixed_carry_matrix_action_at _ _ _ _ _ _ _ _ _ _ _ _
        hq'.wk.wk.wk hD'.wk.wk.wk hF'.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 hp'.wk.wk.wk Prf.hyp0).eqSymm)
    (.eqRefl _)

/-- Left multiplication by the actual original coefficient matrix scales
the determinant of an independent target by the prescribed scalar. -/
theorem monic_carry_coefficient_mul_det_at (q D F S U A X a n c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let det Z := residueDeterminant (modulus P) (productTable P C) (width P) U Z n
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (det (residueMatrixProduct P C M X n)) l ≐
      rem (a * entry (det X) l) (modulus P)) := by
  intro C P p M det hp hl
  let Q := modulus P
  let B := fixedCarryShearPrefix P C X M n p n
  let G := scaleResidueRow P C B (scaledUnit P a) n p
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have same := fixed_carry_product_residues q D F S A X a n c hq hD hF hp
  have action := residue_determinant_matrix_congr_at Q (productTable P C) (width P) U
    (residueMatrixProduct P C M X n) G n l pos hl same
  have scale := monic_scaled_residue_row_determinant_at q D F S U B a n p l hq hD hF hp hl
  have shear := monic_fixed_carry_prefix_preserves_determinant q D F S U X M n p n l hq hD hF (le_refl n) hp hl
  exact action.eqTrans (scale.eqTrans (congrAp2 remF (congrMul (.eqRefl a) shear) (.eqRefl Q)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientDeterminant
