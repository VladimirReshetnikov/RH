import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueFirstPivotProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack
import IPRADerivations.Core.BinderTactics

/-! The determinant of a trailing square with a cleared first column is
its original addressed diagonal factor times the next trailing determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSuffixDeterminant

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueFirstPivotProduct (monic_residue_first_pivot_product_at)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor subst_orderedResidueMinor)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot subst_clearedOutsidePivot)
open HeckeColengthResidueSuffix
  (residueSquareSuffix subst_residueSquareSuffix residue_square_suffix_at residue_square_suffix_deleted)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 840000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem suffix_diagonal_cell (A o m : PTm k) :
    Γ ⊢[PRAAx] cell (residueSquareSuffix A o (succ m)) zero zero ≐ cell A o o := by
  have live : Γ ⊢[PRAAx] lt zero (succ m) := Order.lt_succ_of_le (zero_le m)
  have read := residue_square_suffix_at A o (succ m) zero zero live live
  exact read.eqTrans (entry_congr (entry_congr (.eqRefl A) (add_zero o)) (add_zero o))

/-- The packed determinants of adjacent trailing squares satisfy the
literal original diagonal recurrence, with no change of coordinates. -/
theorem monic_residue_suffix_determinant_step (q D F S U A o m : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let B := residueSquareSuffix A o (succ m)
    let R := residueSquareSuffix A (succ o) m
    (Γ ⊢[PRAAx] clearedOutsidePivot B m zero zero d) →
    (Γ ⊢[PRAAx] residueDeterminant Q T d U B (succ m) ≐
      productVector Q T d (cell A o o) (residueDeterminant Q T d U R m)) := by
  intro C P Q d T B R cleared
  let head := cell A o o
  let tail := orderedResidueMinor B m zero zero
  let V := residueDeterminant Q T d U tail m
  let W := residueDeterminant Q T d U R m
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have combined : Γ ⊢[PRAAx] residueDeterminant Q T d U B (succ m) ≐ productVector Q T d (cell B zero zero) V := by
    refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
    ipra_enter [hl] with [hq, hD, hF, cleared]
      using [C, P, Q, d, T, B, tail, V, modulus, width, two, one, pw]
    exact monic_residue_first_pivot_product_at _ _ _ _ _ _ _ (var 0) hq hD hF hl cleared
  have tails : Γ ⊢[PRAAx] equalResidues Q d V W := by
    ipra_enter [hl] with [positive] using [P, C, Q, d, T, B, R, V, W, tail, modulus]
    exact congrAp2 remF (residue_determinant_matrix_congr_at _ _ _ _ _ _ _ (var 0)
      positive hl (residue_square_suffix_deleted _ _ _ _ _)) (.eqRefl _)
  have heads : Γ ⊢[PRAAx] equalResidues Q d (cell B zero zero) head := by
    ipra_enter [_hl] with [hcell := suffix_diagonal_cell (Γ := Γ) A o m] using [B, head]
    exact congrAp2 remF (entry_congr hcell (.eqRefl (var 0))) (.eqRefl _)
  exact combined.eqTrans (product_vector_congr_residues Q T d (cell B zero zero) V head W positive heads tails)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSuffixDeterminant
