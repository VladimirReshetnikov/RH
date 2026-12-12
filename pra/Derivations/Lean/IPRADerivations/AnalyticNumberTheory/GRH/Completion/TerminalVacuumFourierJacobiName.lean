import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierJacobiWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPointName

/-! The native normalized Jacobi name at the stored Fourier coordinate
is read at the same bounded period label for every frame row. The
normalizing origin is common to the two original evaluations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierJacobiName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumFourierJacobiWindow (fullNumerator reducedNumerator window_at_address)
open TerminalVacuumFourierShiftRows (sourceData torsionDenominator)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiPointName (nameF data name_at)
open TerminalVacuumJacobiScheduled (phase gaussian coefficient tail)
open TerminalVacuumPeriodResidue (address modulus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- In every observation of the actual name, the bounded address
computes the same normalized value as the two full signed trace
numerators of the literal Fourier frame. -/
theorem name_at_address (s d M P X G Z j k : PTm n) (u v : ZT n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    let x := sourceData M P X G Z j
    let D := torsionDenominator M P
    let z := address (modulus D) u v
    let full := data D d (fullNumerator false d P k x u v) (fullNumerator true d P k x u v)
    let reduced := data D d (reducedNumerator false d P k x D z) (reducedNumerator true d P k x D z)
    Γ ⊢[PRAAx] lt z (modulus D*modulus D) ⋏ (ap2 nameF s full ≐ ap2 nameF s reduced) := by
  intro x D z full reduced
  let E := unit s
  let r := coefficient D d E
  let p := phase D d E
  let q := gaussian D d E
  let L := tail d E
  have h := window_at_address p q d (numerator d r) (denominator r) (succ L) M P X G Z j k u v hM hP
  exact .andI h.andE₁ ((name_at s D d _ _).eqTrans
    ((qmul_congr (.eqRefl _) h.andE₂).eqTrans (name_at s D d _ _).eqSymm))

#print axioms name_at_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierJacobiName
