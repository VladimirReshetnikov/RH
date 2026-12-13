import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullShear
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProductFold

/-! Addition commutes with the finite sum of residue vectors. All
coordinates are reduced in the same packet, including the empty sum. -/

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
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem double_zero (q D : PTm n) :
    Γ ⊢[PRAAx] sumVector q D (digitRows q D zero) (digitRows q D zero) ≐ digitRows q D zero := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_sumVector,subst_digitRows]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (Syn.shift q) _) hl
  exact (sum_vector_at _ _ _ _ _ hl).eqTrans
    ((congrAp2 remF ((congrAdd z z).eqTrans (add_zero _)) (.eqRefl _)).eqTrans
      ((rem_zero _).eqTrans z.eqSymm))

private theorem unfold_four (q D A B C E l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (sumVector q D (sumVector q D A B) (sumVector q D C E)) l ≐
      rem ((entry A l + entry B l) + (entry C l + entry E l)) q := by
  have pos := Common.pos_of_one_le hq
  exact (sum_vector_at _ _ _ _ _ hl).eqTrans
    (rem_add_congr pos (rem_eq_of_eq_rem pos (sum_vector_at _ _ _ _ _ hl))
      (rem_eq_of_eq_rem pos (sum_vector_at _ _ _ _ _ hl)))

theorem residue_sum_shuffle (q D A B C E : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q D (sumVector q D A B) (sumVector q D C E) ≐
      sumVector q D (sumVector q D A C) (sumVector q D B E) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector]
  refine (unfold_four _ _ _ _ _ _ _ hq hl).eqTrans (Prf.eqTrans ?_
    (unfold_four _ _ _ _ _ _ _ hq hl).eqSymm)
  exact congrAp2 remF (by ipra_ring) (.eqRefl _)

theorem replay_fold_add (f g h : PTm 2) (q D N x y z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ sumVector (Syn.shift q) (Syn.shift D)
        (inst2 g (var 0) (Syn.shift y)) (inst2 h (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] residueVectorSumFold f q D N x ≐
      sumVector q D (residueVectorSumFold g q D N y) (residueVectorSumFold h q D N z) := by
  ipra_induct_upto N using [subst_residueVectorSumFold,subst_sumVector]
  · exact (residue_vector_sum_fold_zero _ _ _ _).eqTrans ((sum_congr _ _
      (residue_vector_sum_fold_zero _ _ _ _) (residue_vector_sum_fold_zero _ _ _ _)).eqTrans
        (double_zero _ _)).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_residueVectorSumFold,subst_sumVector]
    refine (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans ((sum_congr _ _ ih
      (terms.allOpen.wk.wk.impE hi)).eqTrans ?_)
    exact (residue_sum_shuffle _ _ _ _ _ _ hq).eqTrans (sum_congr _ _
      (residue_vector_sum_fold_succ _ _ _ _ _).eqSymm (residue_vector_sum_fold_succ _ _ _ _ _).eqSymm)

theorem replay_fold_congr (f : PTm 2) (q D N x y : PTm n)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 f (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] residueVectorSumFold f q D N x ≐ residueVectorSumFold f q D N y := by
  ipra_induct_upto N using [subst_residueVectorSumFold]
  · exact (residue_vector_sum_fold_zero _ _ _ _).eqTrans (residue_vector_sum_fold_zero _ _ _ _).eqSymm
  · ipra_step [ih,hi] using [subst_residueVectorSumFold]
    exact (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans
      ((sum_congr _ _ ih (terms.allOpen.wk.wk.impE hi)).eqTrans (residue_vector_sum_fold_succ _ _ _ _ _).eqSymm)

#print axioms residue_sum_shuffle
#print axioms replay_fold_add
#print axioms replay_fold_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
