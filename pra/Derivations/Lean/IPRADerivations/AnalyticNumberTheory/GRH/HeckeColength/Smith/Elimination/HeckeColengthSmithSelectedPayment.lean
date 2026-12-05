import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthSelectedPivot
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientSearch
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithInitialPayment
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithCanonicalBit
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRemainder

/-! Run the paid Smith computation on the minor and quotient returned
by the original augmented-column search. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSelectedPayment

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthColumnDivisibility (divisible_source_column_cell_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (subst_divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width order unitWord selectedMinor subst_selectedMinor
  augmented_cell_at augmented_coordinate_identity identityCoordinate)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthQuotientSearch (selectedQuotientBit subst_selectedQuotientBit selectedQuotientSearch
  searchLimit selected_quotient_search_accepted)
open HeckeColengthQuotientWitness (quotientProduct quotient_witness_at scaledUnit)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector selectedDeterminant subst_selectedDeterminant residue_word_vector_at)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithElimination (smithState)
open HeckeColengthSmithEliminationDeterminant (smithDeterminantPaid smithStateDeterminant)
open HeckeColengthSmithInitialPayment (monic_smith_initial_paid)
open HeckeColengthSmithMatrixMinimum
  (smithMatrixCells subst_smithMatrixCells smith_matrix_cells_index_at)
open HeckeColengthSmithRemainder (divisible_row_congr)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 670000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scaled_unit_coordinate_eq (P a l : PTm k) (live : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (scaledUnit P a) l ≐
      entry (scalarVector (modulus P) (width P) a (unitVector P)) l := by
  have enc := (augmented_cell_at P a zero (order P) l live).eqTrans
    (augmented_coordinate_identity P a zero (order P) l (le_refl (order P)))
  have index : Γ ⊢[PRAAx] eqb zero (monus (order P) (order P)) ≐ one :=
    (Common.congrEqb (.eqRefl zero) (monus_self (order P))).eqTrans (eqb_of_eq (.eqRefl zero))
  have digit := residue_word_vector_at (modulus P) (width P) (unitWord P) l live
  have weight := (congrMul index (.eqRefl a)).eqTrans (one_mul a)
  have same : Γ ⊢[PRAAx] identityCoordinate P a zero (order P) l ≐
      rem (a * entry (unitVector P) l) (modulus P) :=
    congrAp2 remF (congrMul weight digit.eqSymm) (.eqRefl _)
  exact enc.eqTrans (same.eqTrans (scalar_vector_at (modulus P) (width P) a (unitVector P) l live).eqSymm)

/-- The exact selected quotient test pays the literal determinant
against the same scalar vector used by the Smith recurrence. -/
theorem selected_quotient_payment (P C v a W K : PTm k)
    (accepted : Γ ⊢[PRAAx] selectedQuotientBit P C v a W K ≐ one) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    Γ ⊢[PRAAx] productVector Q T d (selectedDeterminant P v W C) (residueWordVector Q d K) ≐
      scalarVector Q d a U := by
  intro Q d T U
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [live] with [accepted] using [Q, d, T, U, modulus, width, unitVector, unitWord, residueWordVector]
  exact (quotient_witness_at _ _ _ _ _ _ live accepted).eqTrans (scaled_unit_coordinate_eq _ _ _ live)

/-- The literal minor selected from the augmented source has canonical
digits, including when its width is zero. -/
theorem smith_selected_minor_canonical (P v W : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) (selectedMinor P v W) (order P) ≐ one := by
  refine (smith_canonical_bit_reflect (modulus P) (width P) (selectedMinor P v W) (order P)).iffMpr ?_
  ipra_enter [live] with [positive] using [modulus, width, order]
  have mkHn {Δ} (hl : Δ ⊢[PRAAx] lt (var 0) (order (Syn.shift P) * order (Syn.shift P))) :
      Δ ⊢[PRAAx] le one (order (Syn.shift P)) := by
    refine (zero_or_succ _).orE ?_
      (le_congr (.eqRefl one) (eq_succ_pred Prf.hyp0).eqSymm (Order.succ_le_succ (zero_le _)))
    exact .botE _ (lt_irrefl (var 0) _ (lt_of_lt_of_le
      (lt_congr (.eqRefl _) ((congrMul Prf.hyp0 Prf.hyp0).eqTrans (mul_zero zero)) hl.wk) (zero_le _)))
  have hn := mkHn live
  exact divisible_row_congr _ _ one (smith_matrix_cells_index_at _ _ (var 0) live).eqSymm
    (divisible_source_column_cell_at _ _ one _ _ _ _
      (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hn) live)
      (selected_minor_source_column_reduced _ _ _ _ positive (rem_lt _ _ hn)))

/-- A successful original search supplies both initial guards for
the exact selected source matrix, without a separate input matrix
word or payment witness. -/
theorem monic_selected_search_initial_guards (p D S H v : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let m := order P
    let U := unitVector P
    let result := selectedQuotientSearch P C v (pw p H)
    let W := fstT result
    let A := selectedMinor P v W
    let K := residueWordVector Q d (sndT result)
    let initial := smithStateDeterminant P C U (smithState A m zero U)
    (Γ ⊢[PRAAx] lt result (searchLimit P)) →
    (Γ ⊢[PRAAx] (smithCanonicalBit Q d A m ≐ one) ⋏ smithDeterminantPaid P C p H initial K) := by
  intro q C P Q d m U result W A K initial success
  have accepted := (selected_quotient_search_accepted P C v (pw p H) success).andE₂.andE₂
  have paid := selected_quotient_payment P C v (pw p H) W (sndT result) accepted
  have hq := pw_one_le (le_trans le_one_two (prime_of_test hpc).andE₁) (succ H)
  have positive := raw_packet_modulus_positive q D C S hq
  exact .andI (smith_selected_minor_canonical P v W positive)
    (monic_smith_initial_paid p D S H A m K hpc hD paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSelectedPayment
