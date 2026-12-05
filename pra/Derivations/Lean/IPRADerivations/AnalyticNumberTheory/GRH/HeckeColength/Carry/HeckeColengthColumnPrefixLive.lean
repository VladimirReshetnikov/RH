import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryReducedColumn
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthSelectedPivot

/-!
# The pivot is live at every computed carrying stage

The selected source matrix starts with canonical digits. The literal
carrying step reduces the whole succeeding matrix, and the same accepted
prime polynomial supplies each new search.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixLive

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCarryReducedColumn (scaled_carry_source_column_reduced)
open HeckeColengthCarryScale (scaledCarryTable)
open HeckeColengthColumnPrefix
  (carryColumnPrefix subst_carryColumnPrefix carry_column_prefix_zero carry_column_prefix_succ)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot)
open HeckeColengthPrescribedPivot (monic_prescribed_source_pivot_live)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def livePivot (P C B m j : PTm k) : Fm PTm k :=
  lt (choosePivot P C (sourceColumn B m j) m) m

ipra_subst livePivot [subst_lt, subst_choosePivot, subst_sourceColumn]

private theorem pivot_congr (P C m j : PTm k) {A B : PTm k} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] choosePivot P C (sourceColumn A m j) m ≐ choosePivot P C (sourceColumn B m j) m := by
  ipra_congr (choosePivot (var 0) (var 1) (sourceColumn (var 2) (var 3) (var 4)) (var 3) : PTm 5)
    with [.eqRefl P, .eqRefl C, h, .eqRefl m, .eqRefl j]

private theorem advance_live_pivot (p D S A E m H j : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let B := carryColumnPrefix P C A p E m j
    (Γ ⊢[PRAAx] livePivot P C B m j) →
    (Γ ⊢[PRAAx] livePivot P C (carryColumnPrefix P C A p E m (succ j)) m (succ j)) := by
  intro q C P B live
  let a := pw p (entry E j)
  let after := scaledCarryTable P C B a m j
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq := raw_packet_modulus_positive q D C S (pw_one_le (le_trans le_one_two hp) (succ H))
  have hm : Γ ⊢[PRAAx] le one m := le_trans (Order.succ_le_succ (zero_le (succ j))) hj
  have reduced := scaled_carry_source_column_reduced P C B a m j (succ j) hq hj live
  have hit := monic_prescribed_source_pivot_live p D S after (succ j) m H hpc hD hm found reduced
  exact lt_congr (pivot_congr P C m (succ j) (carry_column_prefix_succ P C A p E m j).eqSymm) (.eqRefl m) hit

/-- The successive real carrying operations keep finding a live row.
Only the first source column needs an external reduction certificate. -/
theorem monic_prescribed_column_prefix_live (p D S A E m H J : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hJ : Γ ⊢[PRAAx] lt J m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn (carryColumnPrefix P C A p E m J) m J) m) m) := by
  intro q C P first
  let I := livePivot (Syn.shift P) (Syn.shift C)
    (carryColumnPrefix (Syn.shift P) (Syn.shift C) (Syn.shift A) (Syn.shift p) (Syn.shift E) (Syn.shift m) (var 0))
    (Syn.shift m) (var 0)
  have hm : Γ ⊢[PRAAx] le one m := le_trans (Order.succ_le_succ (zero_le J)) hJ
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst J) := by
    refine qfIndUpTo J trivial ?_ ?_
    · simp only [I, subst_livePivot, subst_carryColumnPrefix, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact lt_congr (pivot_congr P C m zero (carry_column_prefix_zero P C A p E m).eqSymm) (.eqRefl m)
        (monic_prescribed_source_pivot_live p D S A zero m H hpc hD hm found first)
    · refine .impI ?_
      have hpc' := hpc.shift; have hD' := hD.shift; have found' := found.shift; have hJ' := hJ.shift
      simp only [I, subst_livePivot, subst_carryColumnPrefix, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      simp [Fm.shift, Syn.shift, P, C, q] at hpc' hD' found' hJ' ⊢
      exact advance_live_pivot _ _ _ _ _ _ _ _ hpc'.wk.wk hD'.wk.wk found'.wk.wk
        (lt_of_le_of_lt Prf.hyp0 hJ'.wk.wk) Prf.hyp1
  simp only [I, subst_livePivot, subst_carryColumnPrefix, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at upto
  exact upto

/-- The exact original selected minor starts the checked column prefix. -/
theorem monic_prescribed_selected_column_prefix_live (p D S v W E H J : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let m := order P
    let A := selectedMinor P v W
    (Γ ⊢[PRAAx] lt J m) →
    (Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn (carryColumnPrefix P C A p E m J) m J) m) m) := by
  intro q C P m A hJ
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have hq := raw_packet_modulus_positive q D C S (pw_one_le (le_trans le_one_two hp) (succ H))
  exact monic_prescribed_column_prefix_live p D S A E m H J hpc hD found hJ
    (selected_minor_source_column_reduced P v W zero hq (lt_of_le_of_lt (zero_le J) hJ))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixLive
