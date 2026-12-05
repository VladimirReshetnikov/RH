import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisTransport
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithGlobalLaplace

/-! Active reconstructed rows annihilate the previously selected
source columns, and the new pivot column joins them after its deletion. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumns

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_different)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotData subst_dotData dotBody dot_body_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_two_width_assoc_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueZeroFold (product_vector_zero)
open HeckeColengthSmithBasisPrefix (deleteBasisRow)
open HeckeColengthSmithBasisTransport (delete_basis_row_product_at)
open HeckeColengthSmithClearing (smithRowClear)
open HeckeColengthSmithColumnAction (smithColumnAgreement smith_column_action_at)
open HeckeColengthSmithGlobalLaplace (monic_smith_global_column_cleared)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSmithRowMatrix (smithRowMatrix monic_smith_row_matrix_action_at)
open HeckeColengthSourceMinimum (minimumValuationPosition)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates zero_coordinates_at)

set_option autoImplicit false
set_option maxHeartbeats 830000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The original addressed column has zero live residues on the active rows. -/
def smithZeroColumn (d A n j : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ zeroCoordinates (cell (Syn.shift A) (var 0) (Syn.shift j)) (Syn.shift d))
ipra_subst smithZeroColumn [subst_lt, subst_zeroCoordinates, subst_cell, Syn.subst_shift, Syn.shift_subst]

theorem smith_zero_column_at (d A n j i : PTm k)
    (zeros : Γ ⊢[PRAAx] smithZeroColumn d A n j) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] zeroCoordinates (cell A i j) d := by
  ipra_elim zeros at i with [hi] using [smithZeroColumn]

/-- Every row operation preserves the zero column independently
of the entries of its coefficient matrix. -/
theorem smith_left_product_zero_column_at (P C L A n N i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j N) (hl : Γ ⊢[PRAAx] lt l (width P))
    (zeros : Γ ⊢[PRAAx] smithZeroColumn (width P) A n j) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C L A n N) i j) l ≐ zero := by
  refine (residue_matrix_product_rect_at P C L A n N i j l hi hj hl).eqTrans
    ((congrAp2 remF (sum_zero_of_bounded dotBody (dotData P C L A i j l) n ?_) (.eqRefl (modulus P))).eqTrans
      (rem_zero (modulus P)))
  ipra_enter [hs] with [hl, zeros] using [width]
  exact (dot_body_at _ _ _ _ _ _ (var 0) _).eqTrans
    (zero_coordinates_at _ _ _ (product_vector_zero _ _ _ _ _
      (.orI₂ (smith_zero_column_at _ _ _ _ _ zeros hs))) hl)

/-- An original column already killed by the previous active basis
stays zero after the next actual coefficient product and ordered deletion. -/
theorem monic_smith_retain_killed_column_at (q D F S L B O m N r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (bound : Γ ⊢[PRAAx] le (succ m) N) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j N) :
    let n := succ m
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let D₀ := residueMatrixProductRect P C B O N N
    let B₁ := residueMatrixProductRect P C L B n N
    let nextBasis := deleteBasisRow B₁ m N r
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] smithZeroColumn (width P) D₀ n j) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C nextBasis O N N) i j) l ≐ zero) := by
  intro n C P D₀ B₁ nextBasis live zeros
  let i' := slot r i
  have hi' := slot_bound m r i hi
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have delete := delete_basis_row_product_at P C B₁ O m N r i j l positive bound hi hj live
  have compose := monic_residue_matrix_product_two_width_assoc_at q D F S L B O n N N
    i' j l hq hD hF hi' bound hj live
  exact delete.eqTrans (compose.eqTrans (smith_left_product_zero_column_at P C L D₀ n N i' j l hi' hj live zeros))

/-- The original current pivot column is newly zero on every surviving
reconstructed basis row, with the exact original source-column address. -/
theorem monic_smith_new_killed_column_at (p D S A B O columns m N H i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (bound : Γ ⊢[PRAAx] le (succ m) N) (hi : Γ ⊢[PRAAx] lt i m) :
    let n := succ m
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let Z := smithMatrixCells A n
    let t := minimumValuationPosition p (succ H) d Z (n*n)
    let a := quo t d
    let r := quo a n
    let c := rem a n
    let L := smithRowMatrix P C A r c n
    let B₁ := residueMatrixProductRect P C L B n N
    let nextBasis := deleteBasisRow B₁ m N r
    let original := entry columns c
    let oldReading := residueMatrixProductRect P C B O N N
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] lt original N) →
    (Γ ⊢[PRAAx] smithColumnAgreement Q d A oldReading n c original) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C nextBasis O N N) i original) l ≐ zero) := by
  intro n q F C P Q d Z t a r c L B₁ nextBasis original oldReading strict reduced origin agree live
  let i' := slot r i
  let X := smithRowClear P C A r c n
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hd : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hn : Γ ⊢[PRAAx] le one n := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p (succ H) d A n hd hn
  have hr := loc.andE₁
  have hc := loc.andE₂.andE₁
  have hi' := slot_bound m r i hi
  have cleared := monic_smith_global_column_cleared p D S A m H hpc hD found strict reduced
  have zeros : Γ ⊢[PRAAx] zeroCoordinates (cell X i' c) d := by
    ipra_elim cleared at i' with [hi', slot_different r i] using [clearedOutsidePivot]
  have digit := zero_coordinates_at (cell X i' c) d l zeros live
  have step := monic_smith_row_matrix_action_at q D F S A r c n i' c l hq hD fit hr hi' hc live
  have rel := smith_column_action_at P C L A oldReading n n N i' c original l positive hi' hc origin live agree
  have compose := monic_residue_matrix_product_two_width_assoc_at q D F S L B O n N N
    i' original l hq hD fit hi' bound origin live
  have delete := delete_basis_row_product_at P C B₁ O m N r i original l positive bound hi origin live
  exact delete.eqTrans (compose.eqTrans (rel.eqSymm.eqTrans
    (step.eqTrans ((congrAp2 remF digit (.eqRefl Q)).eqTrans (rem_zero Q)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumns
