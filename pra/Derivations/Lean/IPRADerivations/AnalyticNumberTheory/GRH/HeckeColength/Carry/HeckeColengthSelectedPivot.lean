import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPrescribedPivot

/-!
# A live pivot in the actual selected augmented source matrix

The selected packed edge and scalar identity cells both read
canonical residues. This supplies the normalized pivot search with
the original source column and no caller-supplied row bounds.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedPivot

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor
  (modulus width order originalCoordinate identityCoordinate augmentedCoordinate augmented_coordinate_original
    augmented_coordinate_identity selectedMinor subst_selectedMinor selectedColumn selected_minor_coordinate_at)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot)
open HeckeColengthPrescribedPivot (monic_prescribed_source_pivot_live)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem augmented_coordinate_reduced (P v i c l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] lt (augmentedCoordinate P v i c l) (modulus P) := by
  refine .orE (lt_or_le c (order P)) ?_ ?_
  · exact lt_congr (augmented_coordinate_original P v i c l Prf.hyp0).eqSymm (.eqRefl _) (rem_lt _ _ hq.wk)
  · exact lt_congr (augmented_coordinate_identity P v i c l Prf.hyp0).eqSymm (.eqRefl _) (rem_lt _ _ hq.wk)

/-- Every live coordinate of the chosen column in the exact packed
minor is reduced, hence divisible by one at the packet width. -/
theorem selected_minor_source_column_reduced (P v W c : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hc : Γ ⊢[PRAAx] lt c (order P)) :
    Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one
      (sourceColumn (selectedMinor P v W) (order P) c) (order P) := by
  have hq' := hq.shift.shift; have hc' := hc.shift.shift
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hq' hc' ⊢
  exact .andI (lt_congr ((entry_congr (source_column_at _ _ _ _ Prf.hyp1) (.eqRefl (var 0))).eqTrans
    (selected_minor_coordinate_at _ _ _ _ _ _ Prf.hyp1 hc'.wk.wk Prf.hyp0)).eqSymm (.eqRefl _)
      (augmented_coordinate_reduced _ _ _ _ _ hq'.wk.wk)) (rem_one _)

/-- The original selected augmented matrix has a live pivot
in the given column at the prescribed prime-power precision. -/
theorem monic_prescribed_selected_minor_pivot_live (p D S v W c H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let A := selectedMinor P v W
    (Γ ⊢[PRAAx] lt c (order P)) →
    (Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn A (order P) c) (order P)) (order P)) := by
  intro q C P A hc
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have pos : Γ ⊢[PRAAx] le one q := pw_one_le (le_trans le_one_two hp) (succ H)
  have hq : Γ ⊢[PRAAx] le one (modulus P) := raw_packet_modulus_positive q D C S pos
  have hn : Γ ⊢[PRAAx] le one (order P) := le_trans (Order.succ_le_succ (zero_le c)) hc
  exact monic_prescribed_source_pivot_live p D S A c (order P) H hpc hD hn found
    (selected_minor_source_column_reduced P v W c hq hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedPivot
