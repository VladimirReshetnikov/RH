import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBasisInsertion
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithEmittedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnTest

/-! Inserting the selector for an emitted pivot row before multiplying
by the emitted basis reconstructs that row in its old active location. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackfillProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertion (compressed inverse_before_skip)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity monic_residue_identity_left_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisInsertion (insertBasisRow subst_insertBasisRow insert_basis_row_pivot insert_basis_row_other)
open HeckeColengthSmithBasisPrefix (deleteBasisRow subst_deleteBasisRow delete_basis_row_at)
open HeckeColengthSmithColumnAction (smithColumnAgreement subst_smithColumnAgreement smith_column_agreement_at)
open HeckeColengthSmithEmittedProjection (residue_matrix_product_rect_agrees_at_row)
open HeckeColengthSmithKilledColumnTest (shiftTwo zeroColumnContext zero_column_row_bound
  zero_column_digit_bound zero_column_hyp)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 890000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Inserting the emitted row's selector reconstructs the previously
transformed basis at every ambient projection coordinate. Previous
backward coefficients read the already retained smaller basis. -/
theorem monic_smith_backfill_product_at (q D F S E K V retained m m₀ n t r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (capacity : Γ ⊢[PRAAx] le (succ m) n) (bound : Γ ⊢[PRAAx] le m m₀)
    (ht : Γ ⊢[PRAAx] lt t n) (hr : Γ ⊢[PRAAx] lt r (succ m)) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hj : Γ ⊢[PRAAx] lt j n) (pivot : Γ ⊢[PRAAx] entry E t ≐ entry V r)
    (retainedRead : Γ ⊢[PRAAx] retained ≐ deleteBasisRow V m n r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let old := residueMatrixProductRect P C K E n n
    let R := insertBasisRow K (entry (residueIdentity P n) t) m r
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] smithColumnAgreement Q d old retained m₀ j j) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C R E n n) i j) l ≐ rem (entry (cell V i j) l) Q) := by
  intro C P Q d old R hl previous
  let I := residueIdentity P n
  let tRow := entry I t
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have inAmbient := lt_of_lt_of_le hi capacity
  refine .orE (eq_or_ne i r) ?_ ?_
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have row : Δ ⊢[PRAAx] entry R i ≐ entry I t :=
      (entry_congr (.eqRefl R) same).eqTrans (insert_basis_row_pivot K tRow m r hr).wk
    have transfer := residue_matrix_product_rect_agrees_at_row P C R I E n n i t j l
      positive.wk inAmbient.wk ht.wk hj.wk hl.wk row
    have read : Δ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C I E n n) t j) l ≐ rem (entry (cell E t j) l) Q :=
      (monic_residue_identity_left_at q D F S E n t j l hq hD hF ht hj hl).wk
    have eq := (entry_congr (entry_congr pivot.wk (.eqRefl j)) (.eqRefl l)).eqTrans
      (entry_congr (entry_congr (entry_congr (.eqRefl V) same.eqSymm) (.eqRefl j)) (.eqRefl l))
    exact transfer.eqTrans (read.eqTrans (congrAp2 remF eq (.eqRefl Q)))
  · let Δ := neg (i ≐ r) :: Γ
    let s := compressed r i
    have off : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have ins := insert_basis_row_other K tRow m r i hi.wk off
    have back := inverse_before_skip m r i hr.wk hi.wk off
    have hs : Δ ⊢[PRAAx] lt s n :=
      lt_of_lt_of_le back.andE₁ (le_trans (le_succ_self m) capacity.wk)
    have transfer := residue_matrix_product_rect_agrees_at_row P C R K E n n i s j l
      positive.wk inAmbient.wk hs hj.wk hl.wk ins
    have remOld := residue_matrix_product_rect_at P C K E n n s j l hs hj.wk hl.wk
    have clean : Δ ⊢[PRAAx] entry (cell old s j) l ≐ rem (entry (cell old s j) l) Q :=
      remOld.eqTrans ((rem_rem' _ (Common.pos_of_one_le positive.wk)).eqSymm.eqTrans
        (congrAp2 remF remOld.eqSymm (.eqRefl Q)))
    have residue := smith_column_agreement_at Q d old retained m₀ j j s previous.wk (lt_of_lt_of_le back.andE₁ bound.wk)
    have cmp : Δ ⊢[PRAAx] rem (entry (cell old s j) l) Q ≐ rem (entry (cell retained s j) l) Q := by
      ipra_elim residue at l with [hl.wk] using [equalResidues]
    have chosen := (entry_congr (entry_congr retainedRead.wk (.eqRefl s)) (.eqRefl j)).eqTrans
      ((delete_basis_row_at V m n r s j back.andE₁ hj.wk).eqTrans
        (entry_congr (entry_congr (.eqRefl V) back.andE₂) (.eqRefl j)))
    exact transfer.eqTrans (clean.eqTrans (cmp.eqTrans (congrAp2 remF (entry_congr chosen (.eqRefl l)) (.eqRefl Q))))

/-- The restored forward-basis column is the correct right operand
for the next inverse multiplication. -/
theorem monic_smith_backfill_product_column (q D F S E K V retained m m₀ n t r j : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (capacity : Γ ⊢[PRAAx] le (succ m) n) (bound : Γ ⊢[PRAAx] le m m₀)
    (ht : Γ ⊢[PRAAx] lt t n) (hr : Γ ⊢[PRAAx] lt r (succ m)) (hj : Γ ⊢[PRAAx] lt j n)
    (pivot : Γ ⊢[PRAAx] entry E t ≐ entry V r)
    (retainedRead : Γ ⊢[PRAAx] retained ≐ deleteBasisRow V m n r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let old := residueMatrixProductRect P C K E n n
    let R := insertBasisRow K (entry (residueIdentity P n) t) m r
    (Γ ⊢[PRAAx] smithColumnAgreement Q d old retained m₀ j j) →
    (Γ ⊢[PRAAx] smithColumnAgreement Q d (residueMatrixProductRect P C R E n n) V (succ m) j j) := by
  intro C P Q d old R previous
  ipra_enter [hi, hl] with [hq, hD, hF, capacity, bound, ht, hr, hj, pivot, retainedRead, previous]
    using [C, P, Q, d, old, R, modulus, width]
  exact (congrAp2 remF
    (monic_smith_backfill_product_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hq hD hF capacity bound ht hr hi hj pivot retainedRead hl previous)
    (.eqRefl _)).eqTrans
    (rem_rem' _ (Common.pos_of_one_le (raw_packet_modulus_positive _ _ _ _ (le_trans le_one_two hq))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackfillProduct
