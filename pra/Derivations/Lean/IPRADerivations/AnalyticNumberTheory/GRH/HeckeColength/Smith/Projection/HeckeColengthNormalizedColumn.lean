import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthFactoredPivot
import IPRADerivations.Core.BinderTactics

/-!
# Divide the actual source column by a common positive factor

Each normalized coefficient is computed from the live residue
coordinate by ordinary integer quotient. The original search only
requires the resulting agreement on those live coordinates.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthNormalizedColumn

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec remainder_small)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthFactoredPivot (commonCoordinateFactor monic_choose_pivot_of_coordinate_factors)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector sourceColumn)
open HeckeColengthPivotSelection (choosePivot)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResiduePrimeDefect (primeDefectQuotient monic_residue_unit_lift_of_prime_congruence)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLift (correctedInverse)
open TerminalJetResidueProducts (equalResidues scaledCoordinates)

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def divideCoordinateBody : PTm 2 :=
  quo (entry (sndT (var 1)) (var 0)) (fstT (var 1))

/-- Divide the live coefficients of a source row by the proposed factor. -/
def normalizedResidueRow (a D X : PTm k) : PTm k :=
  sequence divideCoordinateBody D (pairT a X)

ipra_subst normalizedResidueRow [subst_sequence, subst_pairT]

theorem normalized_residue_row_at (a D X l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (normalizedResidueRow a D X) l ≐ quo (entry X l) a := by
  refine (sequence_decode divideCoordinateBody hl).eqTrans ?_
  simp only [divideCoordinateBody, inst2, quo, subst_ap2, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 quoF (entry_congr (snd_pair a X) (.eqRefl l)) (fst_pair a X)

private def divideRowBody : PTm 2 :=
  normalizedResidueRow (fstT (fstT (var 1))) (sndT (fstT (var 1))) (entry (sndT (var 1)) (var 0))

/-- The table of normalized residues in the original source row order. -/
def normalizedSourceColumn (a D Z n : PTm k) : PTm k :=
  sequence divideRowBody n (pairT (pairT a D) Z)

ipra_subst normalizedSourceColumn [subst_sequence, subst_pairT]

theorem normalized_source_column_row (a D Z n i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] entry (normalizedSourceColumn a D Z n) i ≐ normalizedResidueRow a D (entry Z i) := by
  refine (sequence_decode divideRowBody hi).eqTrans ?_
  simp only [divideRowBody, inst2, subst_normalizedResidueRow, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have fields := fst_pair (Γ := Γ) (pairT a D) Z
  ipra_congr (normalizedResidueRow (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
    with [fields.fstE, fields.sndE, snd_pair (pairT a D) Z, .eqRefl i]

/-- Each coordinate is a reduced residue and a multiple of the factor. -/
def divisibleResidueRow (q D a X : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶
    lt (entry (Syn.shift X) (var 0)) (Syn.shift q) ⋏
    rem (entry (Syn.shift X) (var 0)) (Syn.shift a) ≐ zero)

ipra_subst divisibleResidueRow [subst_entry, subst_ap2, Syn.subst_shift, Syn.shift_subst]

/-- A live digit of a divisible residue row is reduced and divisible by the prescribed factor. -/
theorem divisible_residue_row_at (q D a X l : PTm k)
    (h : Γ ⊢[PRAAx] divisibleResidueRow q D a X) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] lt (entry X l) q ⋏ rem (entry X l) a ≐ zero := by
  ipra_elim h at l with [hl] using [divisibleResidueRow]

/-- Every live source row admits the same positive factor. -/
def divisibleSourceColumn (q D a Z n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶
    divisibleResidueRow (Syn.shift q) (Syn.shift D) (Syn.shift a) (entry (Syn.shift Z) (var 0)))

ipra_subst divisibleSourceColumn [subst_entry, subst_divisibleResidueRow, Syn.subst_shift, Syn.shift_subst]

private theorem divide_source_row_at (q D a Z n i : PTm k) (hi : Γ ⊢[PRAAx] lt i n)
    (h : Γ ⊢[PRAAx] divisibleSourceColumn q D a Z n) :
    Γ ⊢[PRAAx] divisibleResidueRow q D a (entry Z i) := by
  ipra_elim h at i with [hi] using [divisibleSourceColumn]

/-- A reduced residue with a positive common factor is recovered
coordinatewise by multiplying the computed quotient by that factor. -/
theorem normalized_residue_row_factor (q D a X : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a)
    (h : Γ ⊢[PRAAx] divisibleResidueRow q D a X) :
    Γ ⊢[PRAAx] scaledCoordinates q D a (normalizedResidueRow a D X) X := by
  ipra_enter [live] with [hq, ha, h]
  have digit := divisible_residue_row_at _ _ _ _ _ h live
  have exactFactor := (divide_spec _ _ ha).andE₁.eqTrans
    ((congrAdd (.eqRefl _) digit.andE₂).eqTrans (add_zero _))
  exact (remainder_small _ _ hq digit.andE₁).eqSymm.eqTrans
    (congrAp2 remF (exactFactor.eqTrans
      (congrMul (.eqRefl _) (normalized_residue_row_at _ _ _ _ live).eqSymm)) (.eqRefl _))

private theorem normalized_source_factor_row (q D a Z n i : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i n)
    (h : Γ ⊢[PRAAx] divisibleResidueRow q D a (entry Z i)) :
    Γ ⊢[PRAAx] scaledCoordinates q D a (entry (normalizedSourceColumn a D Z n) i) (entry Z i) := by
  have scaled := normalized_residue_row_factor q D a (entry Z i) hq ha h
  ipra_enter [live] with [hi, scaled]
  refine Prf.eqTrans ?_ (congrAp2 remF (congrMul (.eqRefl _)
    (entry_congr (normalized_source_column_row _ _ _ _ _ hi) (.eqRefl _)).eqSymm) (.eqRefl _))
  ipra_elim scaled at (var 0) with [live] using [scaledCoordinates]

/-- The computed normalization supplies the original bounded search
with exactly the common coordinate factor it needs. -/
theorem normalized_source_column_factor (q D a Z n : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a)
    (h : Γ ⊢[PRAAx] divisibleSourceColumn q D a Z n) :
    Γ ⊢[PRAAx] commonCoordinateFactor q D a Z (normalizedSourceColumn a D Z n) n := by
  ipra_enter [live] with [hq, ha, h]
  exact normalized_source_factor_row _ _ _ _ _ _ hq ha live (divide_source_row_at _ _ _ _ _ _ live h)

/-- A residue divisible by the common factor and not by the next
prime multiple produces a normalized coordinate nonzero mod p. -/
theorem normalized_source_coordinate_nonzero (p a D Z n i l : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] le one a)
    (hi : Γ ⊢[PRAAx] lt i n) (hl : Γ ⊢[PRAAx] lt l D)
    (divides : Γ ⊢[PRAAx] rem (entry (entry Z i) l) a ≐ zero)
    (next : Γ ⊢[PRAAx] neg (rem (entry (entry Z i) l) (p*a) ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (entry (entry (normalizedSourceColumn a D Z n) i) l) p ≐ zero) := by
  let M := entry (entry (normalizedSourceColumn a D Z n) i) l
  let X := entry (entry Z i) l
  ipra_enter [proof] with [hp, ha, hi, hl, divides, next]
  have read := (entry_congr (normalized_source_column_row a D Z n i hi) (.eqRefl l)).eqTrans
    (normalized_residue_row_at a D (entry Z i) l hl)
  have quotientZero := (congrAp2 remF read.eqSymm (.eqRefl p)).eqTrans proof
  have factor := (divide_spec a X ha).andE₁.eqTrans ((congrAdd (.eqRefl _) divides).eqTrans (add_zero _))
  have factorAgain := (divide_spec p (quo X a) hp).andE₁.eqTrans
    ((congrAdd (.eqRefl _) quotientZero).eqTrans (add_zero _))
  have positive := le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hp ha)
  refine next.impE ((congrAp2 remF (factor.eqTrans ((congrMul (.eqRefl a) factorAgain).eqTrans
    (by ipra_ring : _ ⊢[PRAAx] a * (p * quo (quo X a) p) ≐ zero + (p * a) * quo (quo X a) p)))
    (.eqRefl (p*a))).eqTrans ((rem_add_mul' (Common.pos_of_one_le positive)).eqTrans (rem_zero (p*a))))

/-- The original selected carry has a live pivot from a common
divisor of the actual source column and a prime inverse of one
computed normalized row. -/
theorem monic_source_pivot_of_normalized_prime_inverse (q D F S p a A c n j B H : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] le one a) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let Z := sourceColumn A n c
    let V := normalizedSourceColumn a d Z n
    let X := entry V j
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d a Z n) →
    (Γ ⊢[PRAAx] pw p (succ H) ≐ Q) →
    (Γ ⊢[PRAAx] equalResidues p d (productVector Q T d X B) (unitVector P)) →
    (Γ ⊢[PRAAx] lt (choosePivot P C Z n) n) := by
  intro C P Q d T Z V X common precision congruence
  let R := primeDefectQuotient Q p d (unitVector P) (productVector Q T d X B)
  let J := correctedInverse Q T d B (scalarVector Q d p R) H
  have inverse : Γ ⊢[PRAAx] productVector Q T d X J ≐ unitVector P :=
    monic_residue_unit_lift_of_prime_congruence q D F S p X B H hq hD hF hp precision congruence
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  exact monic_choose_pivot_of_coordinate_factors q D F S a Z V n j J hq hD hF hj
    (normalized_source_column_factor Q d a Z n positive ha common) inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthNormalizedColumn
