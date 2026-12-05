import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithLaplace
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithNextMinimum

/-! The bounded global minimum supplies the cleared-column guard
of the determinant recurrence on the original packed matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithGlobalLaplace

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueMinorSign (residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithClearing (smithRowClear subst_smithRowClear smithCrossClear monic_smith_row_clear_at)
open HeckeColengthSmithLaplace (monic_smith_cross_laplace_at)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells smithMatrixMinimum
  subst_smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSmithNextMinimum (reduced_matrix_cell)
open HeckeColengthSmithPivotQuotient (monic_smith_pivot_quotient_live)
open HeckeColengthSourceMinimum (minimumValuationPosition subst_minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 830000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem monic_smith_global_column_zero_at (p D S A n H i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n) (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i n) :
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
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] neg (i ≐ r)) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell (smithRowClear P C A r c n) i c) l ≐ zero) := by
  intro q F C P Q d Z t a r c strict reduced hne hl
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have loc := smith_matrix_minimum_position p (succ H) d A n dPos hn
  have hr := loc.andE₁
  have hc := loc.andE₂.andE₁
  have pivot := reduced_matrix_cell Q d A n r c hn hr hc reduced
  have target := reduced_matrix_cell Q d A n i c hn hi hc reduced
  have quotient := monic_smith_pivot_quotient_live p D S A n H i c hpc hD hn found hi hc strict pivot target
  exact monic_smith_row_clear_at q D F S A r c n i l hq hD hr hc hi hne quotient hl

/-- The actual global minimum supplies the full cleared-column guard
on the literal first-side shear, from canonical source coordinates. -/
theorem monic_smith_global_column_cleared (p D S A m H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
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
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] clearedOutsidePivot (smithRowClear P C A r c n) m r c d) := by
  intro n q F C P Q d Z t a r c strict reduced
  ipra_enter [live, away, coord] with [hpc, hD, found, strict, reduced]
    using [n, q, F, C, P, Q, d, Z, t, a, r, c, modulus, width]
  exact monic_smith_global_column_zero_at _ _ _ _ _ _ _ _ hpc hD
    (Order.succ_le_succ (zero_le _)) found live strict reduced away coord

/-- The uniform packed determinant step uses the actual computed minimum,
unchanged pivot, and ordered smaller matrix after both shears. -/
theorem monic_smith_global_laplace_at (p D S U A m H l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let n := succ m
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let Z := smithMatrixCells A n
    let t := minimumValuationPosition p (succ H) d Z (n*n)
    let a := quo t d
    let r := quo a n
    let c := rem a n
    let X := smithCrossClear P C A r c n
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] entry (residueDeterminant Q T d U A n) l ≐
      rem (residueSignBit Q (par (r+c)) * entry (productVector Q T d (cell A r c)
        (residueDeterminant Q T d U (orderedResidueMinor X m r c) m)) l) Q) := by
  intro n q F C P Q d T Z t a r c X hl strict reduced
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hn : Γ ⊢[PRAAx] le one n := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p (succ H) d A n dPos hn
  exact monic_smith_cross_laplace_at q D F S U A r c m l hq hD fit loc.andE₁ loc.andE₂.andE₁ hl
    (monic_smith_global_column_cleared p D S A m H hpc hD found strict reduced)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithGlobalLaplace
