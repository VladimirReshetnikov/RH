import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierPeriodRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCoordinates

/-! The finite torsion section at the stored Fourier coordinate
uses the common period address. The signed corrections are the
same integral coordinates as in the period action. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierJacobiWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open RationalArithmetic (add represents)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSignedCommonDenominator (rescale add_same)
open RationalSupMetric (denominatorOf)
open TerminalVacuumFourierPeriodRows (actionLeft actionRight numerator shiftPeriod original_address)
open TerminalVacuumFourierShiftRows (sourceData torsionDenominator)
open TerminalVacuumJacobiCoordinates (window_congr)
open TerminalVacuumJacobiSummand (heightShift numeratorShift)
open TerminalVacuumJacobiWindow (window window_shift)
open TerminalVacuumPeriodResidue (address modulus)
open TerminalVacuumPeriodRows (rowAt reduced)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fullNumerator (second : Bool) (d P k x : PTm n) (u v : ZT n) :=
  rowAt second (numerator false P k x) (numerator true P k x)
    (actionLeft second) (actionRight second d) u v

def reducedNumerator (second : Bool) (d P k x D z : PTm n) :=
  reduced second D z (numerator false P k x) (numerator true P k x)
    (actionLeft second) (actionRight second d)

private theorem unpack_normalized_shift (D : PTm n) (a r t : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] normalize a D ≐ add (normalize r D) (normalize (ZT.ofNat (two*D)*t) one)) :
    Γ ⊢[PRAAx] ZT.eq a (numeratorShift D r t) := by
  let u := heightShift D t
  let s := normalize u one
  have rs := rescale (Γ := Γ) s one D u (normalize_preserves_value u one (le_refl one))
  have rs' : Γ ⊢[PRAAx] represents s (ZT.ofNat D*u) D := by ipra_lc [represents] ZT.toZ_eq rs
  have total := add_same (normalize r D) s D r _ hD (normalize_preserves_value r D hD) rs'
  have changed : Γ ⊢[PRAAx] represents (normalize a D) (numeratorShift D r t) D :=
    GaussianRationalHorner.scalar_congr e.eqSymm (by ipra_lc [numeratorShift,u]) (.eqRefl _) total
  apply integer_cancel (denominatorOf (normalize a D)) _ _ (RationalArgmin.denominator_positive _)
  apply ZT.derive
  have ea := ZT.toZ_eq (normalize_preserves_value a D hD)
  have eb := ZT.toZ_eq changed
  simp only [ZT.toZ_mul,ZT.toZ_ofNat] at ea eb ⊢
  linear_combination ea - eb

/-- With the actual integral-coordinate row, the full numerator
is its addressed numerator plus a `2D²` lattice multiple. -/
theorem numerator_at_address (second : Bool) (d M P X G Z j k : PTm n) (u v : ZT n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    let x := sourceData M P X G Z j
    let D := torsionDenominator M P
    let z := address (modulus D) u v
    Γ ⊢[PRAAx] lt z (modulus D*modulus D) ⋏
      ZT.eq (fullNumerator second d P k x u v)
        (numeratorShift D (reducedNumerator second d P k x D z) (shiftPeriod second d P k x D u v)) := by
  intro x D z
  have pos : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _
    (TerminalVacuumFourierShiftDenominator.denominator_positive M P hM hP) hP
  have r := original_address second d M P X G Z j k u v hM hP
  exact .andI r.andE₁ (unpack_normalized_shift D _ _ _ pos r.andE₂)

/-- The same bounded period label computes the finite torsion window
for the full family of stored Fourier translates and frame coordinates. -/
theorem window_at_address (p q d c e K M P X G Z j k : PTm n) (u v : ZT n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    let x := sourceData M P X G Z j
    let D := torsionDenominator M P
    let z := address (modulus D) u v
    Γ ⊢[PRAAx] lt z (modulus D*modulus D) ⋏
      (window p q D c e K (fullNumerator false d P k x u v) (fullNumerator true d P k x u v) ≐
        window p q D c e K (reducedNumerator false d P k x D z) (reducedNumerator true d P k x D z)) := by
  intro x D z
  let a := reducedNumerator false d P k x D z
  let b := reducedNumerator true d P k x D z
  let sx := shiftPeriod false d P k x D u v
  let sy := shiftPeriod true d P k x D u v
  have pos : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _
    (TerminalVacuumFourierShiftDenominator.denominator_positive M P hM hP) hP
  have ea := numerator_at_address false d M P X G Z j k u v hM hP
  have eb := numerator_at_address true d M P X G Z j k u v hM hP
  exact .andI ea.andE₁ ((window_congr p q D c e K _ _ _ _ pos ea.andE₂ eb.andE₂).eqTrans
    (window_shift p q D c e K a b sx sy pos))

#print axioms numerator_at_address
#print axioms window_at_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierJacobiWindow
