import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotPermutationProduct
import IPRADerivations.Core.BinderTactics

/-! The packed identity has determinant equal to the packet's residue unit. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueIdentityDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianScalarIdentityDeterminant
  (identityRank subst_identityRank identity_rank_word identity_digit)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix pivot_other_column_at unitVector)
open HeckeColengthPivotPermutationProduct (pivot_determinant_identity_at)
open HeckeColengthPivotUnitReading (unit_product)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector productFold subst_productFold
  product_fold_zero product_fold_succ product_fold_congr_bounded packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant factorBody factorData subst_factorData
  factor_body_at productTerm)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity residue_identity_cell_at)
open HeckeColengthResidueMatrixRelation (shiftThree matrixEntryContext matrix_entry_row_bound matrix_entry_column_bound
  equal_residue_matrices_intro)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitSearch (unitBit subst_unitBit)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem constant_unit_fold (q T D U m : PTm k)
    (unit : Γ ⊢[PRAAx] productVector q T D U U ≐ U) :
    Γ ⊢[PRAAx] productFold (var 1 : PTm 2) q T D U m U ≐ U := by
  ipra_qfind_upto m with
    (productFold (var 1 : PTm 2) (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
      (var 0) (Syn.shift U) ≐ Syn.shift U)
  · exact product_fold_zero (var 1 : PTm 2) q T D U U
  · ipra_step [prior, _hlt] with [unit]
    refine (product_fold_succ (var 1 : PTm 2) _ _ _ _ (var 0) _).eqTrans (.eqTrans ?_ unit)
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _, .eqRefl _, .eqRefl _, prior, .eqRefl (Syn.shift U)] using [inst2, Syn.shift]

private theorem sentinel_identity (P C m : PTm k) :
    Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) m (residueIdentity P m) (pivotMatrix P C zero zero m m) := by
  ipra_enter [hi, hj, _hl]
  exact congrAp2 remF (entry_congr ((residue_identity_cell_at _ _ _ _ hi hj).eqTrans
    (pivot_other_column_at _ _ zero zero _ _ _ _ hi hj (Common.ne_of_lt hj)).eqSymm)
    (.eqRefl (var 0))) (.eqRefl _)

private theorem sentinel_diagonal_product (P C m : PTm k)
    (unit : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (unitVector P) (unitVector P) ≐ unitVector P) :
    Γ ⊢[PRAAx] productTerm (modulus P) (productTable P C) (width P) (unitVector P)
      (pivotMatrix P C zero zero m m) m (identityRank m) ≐ unitVector P := by
  let q := modulus P
  let d := width P
  let T := productTable P C
  let U := unitVector P
  let B := pivotMatrix P C zero zero m m
  let w := wordCode m (identityRank m)
  refine (product_fold_congr_bounded factorBody (var 1 : PTm 2) q T d U m (factorData B m w) U ?_).eqTrans
    (constant_unit_fold q T d U m unit)
  ipra_enter [hi] using [B, w, U]
  have dig := (digit_congr (.eqRefl _) (identity_rank_word _) (.eqRefl (var 0))).eqTrans
    (identity_digit _ (var 0) hi)
  exact (factor_body_at _ _ _ (var 0)).eqTrans
    ((entry_congr (entry_congr (.eqRefl _) dig) (.eqRefl (var 0))).eqTrans
      ((pivot_other_column_at _ _ zero zero _ _ (var 0) (var 0) hi hi (Common.ne_of_lt hi)).eqTrans
        (sel_one (eqb_of_eq (.eqRefl (var 0))))))

/-- The literal identity determinant is the certified unit vector. -/
theorem residue_identity_det_at (P C m l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (cert : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one)
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (residueIdentity P m) m) l ≐ entry (unitVector P) l := by
  have read := residue_determinant_matrix_congr_at (modulus P) (productTable P C) (width P) (unitVector P)
    (residueIdentity P m) (pivotMatrix P C zero zero m m) m l hq hl (sentinel_identity P C m)
  have product := sentinel_diagonal_product P C m (unit_product P C hq cert)
  have digit := residue_word_vector_at (modulus P) (width P) (unitWord P) l hl
  have reduced := (rem_eq_of_eq_rem (Common.pos_of_one_le hq) digit).eqTrans digit.eqSymm
  exact read.eqTrans ((pivot_determinant_identity_at P C zero zero m m l hl).eqTrans
    ((congrAp2 remF (entry_congr product (.eqRefl l)) (.eqRefl (modulus P))).eqTrans reduced))

/-- Any zero-width packed residue matrix has determinant equal to the certified unit vector. -/
theorem empty_residue_det (P C A : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) (cert : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) :
    Γ ⊢[PRAAx] residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P) A zero ≐ unitVector P := by
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [live] with [positive, cert]
    using [modulus, width, unitVector, unitWord, residueWordVector, one]
  exact (residue_determinant_matrix_congr_at _ _ _ _ _ _ zero (var 0) positive live
    (by ipra_enter [hi]; exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hi (zero_le _))))).eqTrans
    (residue_identity_det_at _ _ zero (var 0) positive cert live)

/-- The generated monic packet supplies the left identity certificate. -/
theorem monic_residue_identity_det_at (q D F S m l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (residueIdentity P m) m) l ≐ entry (unitVector P) l) := by
  intro C P hl
  exact residue_identity_det_at P C m l (raw_packet_modulus_positive q D C S (le_trans le_one_two hq))
    (raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)) hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueIdentityDeterminant
