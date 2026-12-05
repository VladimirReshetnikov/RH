import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimeInverse
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSourceMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold

/-!
# Run the original pivot search at the computed minimum

At the precision cap the whole reduced column is zero, and the
zero quotient passes at every row. Below the cap the actual prime
multiplication map supplies the inverse of the normalized row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMinimumPivotSearch

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (remainder_small)
open HeckeColengthCappedValuation (capped_valuation_le)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn divisibleResidueRow subst_divisibleResidueRow
  normalizedSourceColumn monic_source_pivot_of_normalized_prime_inverse)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (sourceColumn rowQuotient subst_rowQuotient)
open HeckeColengthPivotQuotient (findQuotient find_quotient_of_witness quotientBit)
open HeckeColengthPivotSelection (choosePivot choose_pivot_of_eligible)
open HeckeColengthPrimeInverse (primeActionInjective primeInverseWord prime_inverse_word_agreement)
open HeckeColengthQuotientSearch (quotientBound subst_quotientBound)
open HeckeColengthQuotientWitness (quotientProduct vector_agreement_reflect)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueZeroFold (product_vector_zero packed_zero_coordinates)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSourceMinimum
  (minimumValuation minimumValuationPosition minimum_valuation_position_live minimum_valuation_divides_source)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every live row is zero in every live coordinate. -/
def zeroSourceColumn (D Z n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ zeroCoordinates (entry (Syn.shift Z) (var 0)) (Syn.shift D))

ipra_subst zeroSourceColumn [subst_entry, subst_zeroCoordinates, Syn.subst_shift, Syn.shift_subst]

private theorem equal_factor_zero_row (q D a X : PTm k)
    (pos : Γ ⊢[PRAAx] le one q) (eq : Γ ⊢[PRAAx] a ≐ q)
    (divides : Γ ⊢[PRAAx] divisibleResidueRow q D a X) :
    Γ ⊢[PRAAx] zeroCoordinates X D := by
  ipra_enter [hl] with [pos, eq, divides]
  have digit := HeckeColengthNormalizedColumn.divisible_residue_row_at _ _ _ _ _ divides hl
  exact (remainder_small _ _ pos digit.andE₁).eqSymm.eqTrans
    ((congrAp2 remF (.eqRefl _) eq.eqSymm).eqTrans digit.andE₂)

private theorem equal_factor_zero_source (q D a Z n : PTm k)
    (pos : Γ ⊢[PRAAx] le one q) (eq : Γ ⊢[PRAAx] a ≐ q)
    (divides : Γ ⊢[PRAAx] divisibleSourceColumn q D a Z n) :
    Γ ⊢[PRAAx] zeroSourceColumn D Z n := by
  ipra_enter [hi] with [pos, eq, divides]
  refine equal_factor_zero_row _ _ _ _ pos eq ?_
  ipra_elim divides at (var 0) with [hi] using [divisibleSourceColumn]

private theorem quotient_of_zero_row (P C X Y : PTm k)
    (pos : Γ ⊢[PRAAx] le one (modulus P)) (hY : Γ ⊢[PRAAx] zeroCoordinates Y (width P)) :
    Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P) := by
  let q := modulus P
  let D := width P
  let T := productTable P C
  let M := quotientProduct P C X zero
  have zero' : Γ ⊢[PRAAx] zeroCoordinates M D :=
    product_vector_zero q T D X (residueWordVector q D zero) (.orI₂ (packed_zero_coordinates q D))
  refine find_quotient_of_witness P C X Y zero (pw_one_le pos D) ?_
  change Γ ⊢[PRAAx] HeckeColengthQuotientWitness.vectorAgreementBit M Y D ≐ one
  refine (vector_agreement_reflect M Y D).iffMpr ?_
  ipra_enter [hl] with [zero', hY] using [D, width]
  exact (zero_coordinates_at _ _ _ zero' hl).eqTrans (zero_coordinates_at _ _ _ hY hl).eqSymm

/-- A zero source column needs no residue inverse to pass the actual
pivot search. The zero word is a valid quotient for every row. -/
theorem choose_pivot_of_zero_source (P C Z n : PTm k)
    (pos : Γ ⊢[PRAAx] le one (modulus P)) (hn : Γ ⊢[PRAAx] le one n)
    (vanishes : Γ ⊢[PRAAx] zeroSourceColumn (width P) Z n) :
    Γ ⊢[PRAAx] lt (choosePivot P C Z n) n := by
  refine choose_pivot_of_eligible P C Z n zero hn ?_
  ipra_enter [hi] with [pos, vanishes] using [rowQuotient, modulus, width]
  refine quotient_of_zero_row _ _ _ _ pos ?_
  ipra_elim vanishes at (var 0) with [hi] using [zeroSourceColumn]

/-- A live pivot is computed from the literal source matrix once
prime multiplication by its selected normalized row is injective
below the precision cap. The cap branch is unconditional. -/
theorem monic_source_pivot_of_minimum_prime_action (q D F S p A c n H : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] le one n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let Z := sourceColumn A n c
    let prec := succ H
    let r := minimumValuationPosition p prec d Z n
    let e := minimumValuation p prec d Z n
    let a := pw p e
    let j := quo r d
    let V := normalizedSourceColumn a d Z n
    (Γ ⊢[PRAAx] pw p prec ≐ Q) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z n) →
    (Γ ⊢[PRAAx] lt e prec ⟶ primeActionInjective P C p (entry V j)) →
    (Γ ⊢[PRAAx] lt (choosePivot P C Z n) n) := by
  intro C P Q d Z prec r e a j V precision reduced injective
  have pos : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have dPos : Γ ⊢[PRAAx] le one d :=
    le_congr (.eqRefl one) (raw_packet_tensor_unit_fields (Γ := Γ) q D C S).andE₂.andE₁.eqSymm hD
  have common := minimum_valuation_divides_source p prec Q d Z n dPos hn reduced
  have live := (minimum_valuation_position_live p prec d Z n dPos hn).andE₁
  refine .orE (lt_or_le e prec) ?_ ?_
  · have prime := prime_inverse_word_agreement P C p (entry V j) hp.wk (injective.wk.impE Prf.hyp0)
    exact monic_source_pivot_of_normalized_prime_inverse q D F S p a A c n j
      (residueWordVector p d (primeInverseWord P C p (entry V j))) H hq.wk hD.wk hF.wk hp.wk
      (pw_one_le hp.wk e) live.wk common.wk precision.wk prime
  · have equal : _ ⊢[PRAAx] a ≐ Q :=
      (congrAp2 powF (le_antisymm (capped_valuation_le _ _ _) Prf.hyp0) (.eqRefl p)).eqTrans precision.wk
    exact choose_pivot_of_zero_source P C Z n pos.wk hn.wk
      (equal_factor_zero_source Q d a Z n pos.wk equal common.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMinimumPivotSearch
