import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryPrefixCells
import IPRADerivations.Algebra.FiniteAlgebra.Pivot.NegativeWord

/-!
# The chosen source column is cleared by the actual residue shears

The published negative quotient word is the scalar multiple by
the residue of minus one. Its product with the pivot therefore
subtracts the exact value certified by the selected quotient search.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryClearance

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
export LeanProofs.IPRA.Algebra.FiniteAlgebra (negative_word_is_scaled add_negative_remainder)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn source_column_at negativeWord rowQuotient)
open HeckeColengthPivotSelection (choosePivot choose_pivot_eligible eligible_quotient_at carryColumn)
open HeckeColengthPivotQuotient (findQuotient quotient_coordinate_at)
open HeckeColengthQuotientSearch (quotientBound)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthCarryShear (chosen_carry_shear_coefficient)
open HeckeColengthCarryPrefix (carryShearPrefix)
open HeckeColengthCarryPrefixCells (carry_shear_nonpivot_cell_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector product_vector_at)
open HeckeColengthResidueAdd (sum_vector_at)
open TerminalJetResidueProducts (product_coordinate_scale_left)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Applying the negative of a successful quotient to its divisor
cancels the target residue in every live coordinate. -/
theorem monic_quotient_clearing_sum_at (q D F S X Y l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let W := findQuotient P C X Y
    (Γ ⊢[PRAAx] lt W (quotientBound P)) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] rem (entry Y l + entry
      (productVector (modulus P) (productTable P C) (width P) (negativeWord P W) X) l) (modulus P) ≐ zero) := by
  intro C P W found hl
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let R := residueWordVector Q d W
  let N := negativeWord P W
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have multiply := quotient_coordinate_at P C X Y l found hl
  have neg := negative_word_is_scaled P W positive
  have comm := monic_raw_product_vector_comm q D F S R X (le_trans le_one_two hq) hD
  have mag : Γ ⊢[PRAAx] entry (productVector Q T d R X) l ≐ entry Y l :=
    (entry_congr comm (.eqRefl l)).eqTrans multiply
  have cancel : Γ ⊢[PRAAx] entry (productVector Q T d N X) l ≐ rem (monus Q one * entry Y l) Q := by
    refine (product_vector_at Q T d N X l hl).eqTrans
      ((product_coordinate_scale_left Q T d R N X (monus Q one) l positive neg).eqTrans ?_)
    exact congrAp2 remF (congrMul (.eqRefl _) ((product_vector_at Q T d R X l hl).eqSymm.eqTrans mag)) (.eqRefl Q)
  exact (congrAp2 remF (congrAdd (.eqRefl (entry Y l)) cancel) (.eqRefl Q)).eqTrans
    (add_negative_remainder Q (entry Y l) positive)

/-- The chosen quotient clears the original coordinate by addition
of the exact negative coefficient times the pivot coordinate. -/
theorem monic_carry_clearing_sum_at (q D F S A a m c i l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A m c) m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] neg (i ≐ p)) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] rem (entry (cell A i c) l + entry
      (productVector (modulus P) (productTable P C) (width P)
        (cell (carryColumn P C A a m c) i p) (cell A p c)) l) (modulus P) ≐ zero) := by
  intro C P p hp hne hl
  let Z := sourceColumn A m c
  let X := entry Z p
  let Y := entry Z i
  let W := rowQuotient P C Z p i
  let Q := modulus P
  let d := width P
  let T := productTable P C
  have found := eligible_quotient_at P C Z m p i (choose_pivot_eligible P C Z m hp) hi
  have clear := monic_quotient_clearing_sum_at q D F S X Y l hq hD found hl
  have coeff := chosen_carry_shear_coefficient P C A a m c i hi hp hne
  have product : Γ ⊢[PRAAx] productVector Q T d
      (cell (carryColumn P C A a m c) i p) (cell A p c) ≐ productVector Q T d (negativeWord P W) X := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, coeff, (source_column_at A m c p hp).eqSymm]
  have row := entry_congr (source_column_at A m c i hi).eqSymm (.eqRefl l)
  exact (congrAp2 remF (congrAdd row (entry_congr product (.eqRefl l))) (.eqRefl Q)).eqTrans clear

/-- In the completed unscaled shear, every live nonpivot row has a
zero in the chosen source column, at each live residue coordinate. -/
theorem monic_carry_shear_source_column_zero (q D F S A a m c i l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i m) (hc : Γ ⊢[PRAAx] lt c m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A m c) m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] neg (i ≐ p)) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (carryShearPrefix P C A a m c m) i c) l ≐ zero) := by
  intro C P p hp hne hl
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let X := cell A i c
  let V := productVector Q T d (cell (carryColumn P C A a m c) i p) (cell A p c)
  have read := carry_shear_nonpivot_cell_at P C A a m c i c hp hi hc hne
  exact (entry_congr read (.eqRefl l)).eqTrans ((sum_vector_at Q d X V l hl).eqTrans
    (monic_carry_clearing_sum_at q D F S A a m c i l hq hD hi hp hne hl))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryClearance
