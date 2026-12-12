import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumPeriodRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierShiftMatrix

/-! Specialize the finite period address to the original Fourier shift
and the principal CM lattice with basis `Ω, Ωβ`, where `β² = β-δ`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierPeriodRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalArithmetic (add)
open RationalIntegerNormalization (normalize)
open TerminalVacuumFourierShiftRows (sourceData torsionDenominator)
open TerminalVacuumFourierTorsionCoordinate (integerTrace integralBasis specialize)
open TerminalVacuumPeriodResidue (address modulus)
open TerminalVacuumPeriodRows (rowAt reduced periodQuotient)
open TerminalVacuumQuadraticCoordinate (matrixValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisConstant (d : PTm n) := two * succ (quo d (num 8))

/-- At the twist class, the constant in the integral basis relation
is exactly `(d+1)/4`. -/
theorem basis_constant (d : PTm n) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] num 4*basisConstant d ≐ succ d := by
  have h := (div_mod_at (x := d) (.eqRefl (num 8))).andE₁.eqTrans (congrAdd (.eqRefl _) class7)
  exact (show Γ ⊢[PRAAx] num 4*basisConstant d ≐ succ (num 8*quo d (num 8)+num 7) by
    unfold basisConstant
    ipra_ring).eqTrans (congrSucc h.eqSymm)

/-- The two rows of multiplication by `β` in the basis `Ω, Ωβ`. -/
def actionLeft (second : Bool) : ZT n := ZT.ofNat (if second then one else zero)
def actionRight (second : Bool) (d : PTm n) : ZT n :=
  if second then ZT.ofNat one else -(ZT.ofNat (basisConstant d))

def numerator (second : Bool) (P k x : PTm n) := integerTrace second P k (phi P) x

def shift (second : Bool) (d P k x D : PTm n) (u v : ZT n) : PTm n :=
  normalize (rowAt second (numerator false P k x) (numerator true P k x)
    (actionLeft second) (actionRight second d) u v) D

def residueShift (second : Bool) (d P k x D z : PTm n) : PTm n :=
  normalize (reduced second D z (numerator false P k x) (numerator true P k x)
    (actionLeft second) (actionRight second d)) D

def shiftPeriod (second : Bool) (d P k x D : PTm n) (u v : ZT n) : ZT n :=
  periodQuotient second D (numerator false P k x) (numerator true P k x)
    (actionLeft second) (actionRight second d) u v

/-- The original unscaled matrix value has the computed two signed
coordinates at denominator `M·P³`. -/
theorem literal_coordinate (d p b M X G Z j k : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hk : Γ ⊢[PRAAx] le k (succ b)) :
    let P := succ b
    let x := sourceData M P X G Z j
    let w := integralBasis d p
    Γ ⊢[PRAAx] matrixValue (TerminalVacuumFourierShiftMatrix.table false P x)
      (TerminalVacuumFourierShiftMatrix.table true P x) P k w ≐
      specialize P k (phi P) w x (torsionDenominator M P) := by
  intro P x w
  exact (TerminalVacuumFourierShiftMatrix.matrix_coordinate b k w x hk).eqSymm.eqTrans
    (TerminalVacuumFourierTorsionCoordinate.torsion_at_translate M P X G Z j k w hM (Common.one_le_succ b))

/-- One bounded period address works for every original translate and
every cyclotomic coordinate. Period quotients remain integral in the
same principal CM basis. -/
theorem original_address (second : Bool) (d M P X G Z j k : PTm n) (u v : ZT n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    let x := sourceData M P X G Z j
    let D := torsionDenominator M P
    let z := address (modulus D) u v
    Γ ⊢[PRAAx] lt z (modulus D*modulus D) ⋏
      (shift second d P k x D u v ≐
        add (residueShift second d P k x D z)
          (normalize (ZT.ofNat (two*D)*shiftPeriod second d P k x D u v) one)) := by
  intro x D z
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _
    (TerminalVacuumFourierShiftDenominator.denominator_positive M P hM hP) hP
  exact TerminalVacuumPeriodRows.at_address second D (numerator false P k x) (numerator true P k x)
    (actionLeft second) (actionRight second d) u v hD

#print axioms basis_constant
#print axioms literal_coordinate
#print axioms original_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierPeriodRows
