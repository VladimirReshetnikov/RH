import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceColumns
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceAlignment

/-! The exact original projection starts at the computed identity basis,
original matrix, and identity column addresses. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceInitial

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixIdentity (residueIdentity monic_residue_identity_left_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueMatrixRelation (matrixEntryContext shiftThree matrix_entry_row_bound
  matrix_entry_column_bound matrix_entry_digit_bound matrix_entry_hyp)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix smith_basis_prefix_zero)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField
  smithState smith_state_field_at smith_elimination_zero)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithSourceAlignment (activeColumnsAgree active_columns_agree_intro)
open HeckeColengthSmithSourceColumns (smithColumnPrefix subst_smithColumnPrefix smith_column_prefix_zero_at)

set_option autoImplicit false
set_option maxHeartbeats 840000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem zero_alignment_at (q D F S p H A n U i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let state := smithElimination P C p H A n U zero
    let B := smithBasisPrefix P C p H A n U zero
    let cols := smithColumnPrefix P C p H A n U zero
    let proj := residueMatrixProductRect P C B A n n
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] rem (entry (cell (smithStateField state 0) i j) l) (modulus P) ≐
      rem (entry (cell proj i (entry cols j)) l) (modulus P)) := by
  intro C P state B cols proj hl
  have matrix : Γ ⊢[PRAAx] smithStateField state 0 ≐ A := by
    refine Prf.eqTrans ?_ (smith_state_field_at A n zero U 0)
    ipra_congr (smithStateField (var 0) 0 : PTm 1)
      with [smith_elimination_zero P C p H A n U] using [subst_smithStateField]
  have existing : Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C (residueIdentity P n) A n n) i j) l ≐
      rem (entry (cell A i j) l) (modulus P) := monic_residue_identity_left_at q D F S A n i j l hq hD hF hi hj hl
  have fixed : Γ ⊢[PRAAx] rem (entry (cell proj i (entry cols j)) l) (modulus P) ≐
      rem (entry (cell A i j) l) (modulus P) := by
    unfold proj B cols
    refine (congrAp2 remF (Prf.eqTrans ?_ existing) (.eqRefl _)).eqTrans
      (rem_rem' _ (Common.pos_of_one_le (raw_packet_modulus_positive q D C S (le_trans le_one_two hq))))
    ipra_congr (entry (cell (residueMatrixProductRect (var 0) (var 1) (var 2) (var 3) (var 4) (var 4))
      (var 5) (var 6)) (var 7) : PTm 8)
      with [.eqRefl P, .eqRefl C, smith_basis_prefix_zero P C p H A n U, .eqRefl A, .eqRefl n,
        .eqRefl i, smith_column_prefix_zero_at P C p H A n U j hj, .eqRefl l]
  exact (congrAp2 remF (entry_congr (entry_congr (entry_congr matrix (.eqRefl i)) (.eqRefl j)) (.eqRefl l))
    (.eqRefl _)).eqTrans fixed.eqSymm

/-- At the initial stage, every active coordinate equals the corresponding
original coordinate projected along the actual computed initial basis. -/
theorem monic_smith_source_alignment_zero (q D F S p H A n U : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let state := smithElimination P C p H A n U zero
    let w := smithStateField state 1
    let B := smithBasisPrefix P C p H A n U zero
    let cols := smithColumnPrefix P C p H A n U zero
    let proj := residueMatrixProductRect P C B A n n
    Γ ⊢[PRAAx] activeColumnsAgree (modulus P) (width P) (smithStateField state 0) proj cols w := by
  intro C P state w B cols proj
  ipra_enter [hj0, hi0, hl] with [hq, hD, hF]
    using [C, P, state, w, B, cols, proj, modulus, width, subst_smithStateField]
  exact zero_alignment_at _ _ _ _ _ _ _ _ _ (var 1) (var 2) (var 0) hq hD hF
    (lt_congr (.eqRefl _) ((smith_elimination_width _ _ _ _ _ _ _ zero).eqTrans (monus_zero _)) hi0)
    (lt_congr (.eqRefl _) ((smith_elimination_width _ _ _ _ _ _ _ zero).eqTrans (monus_zero _)) hj0) hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceInitial
