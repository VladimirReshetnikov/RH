import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierPeriodProduct

/-! The actual Fourier-shift matrix can be multiplied by a principal
lattice period using the common finite address and its integral correction. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierPeriodObservation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (normalize)
open TerminalVacuumFourierPeriodProduct (product value)
open TerminalVacuumFourierPeriodRows (literal_coordinate numerator original_address residueShift shiftPeriod)
open TerminalVacuumFourierShiftRows (sourceData torsionDenominator)
open TerminalVacuumFourierTorsionCoordinate (integralBasis)
open TerminalVacuumPeriodResidue (address modulus)
open TerminalVacuumQuadraticCoordinate (matrixValue)
open TerminalVacuumQuadraticGaussSquare (squareClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observedShift (second : Bool) (d P k x D z : PTm n) (u v : ZT n) :=
  add (residueShift second d P k x D z)
    (normalize (ZT.ofNat (two*D)*shiftPeriod second d P k x D u v) one)

/-- At the literal matrix value and a common period address, the two
observed rows have the original finite quadratic-phase error. This
holds at every retained translate and every supported frame coordinate. -/
theorem matrix_period (d p b M X G Z j k E : PTm n) (u v : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hM : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] le k (succ b))
    (hE : Γ ⊢[PRAAx] le one E) (late : Γ ⊢[PRAAx] le (squareClock d E) p) :
    let P := succ b
    let x := sourceData M P X G Z j
    let D := torsionDenominator M P
    let w := integralBasis d p
    let z := address (modulus D) u v
    let s := matrixValue (TerminalVacuumFourierShiftMatrix.table false P x)
      (TerminalVacuumFourierShiftMatrix.table true P x) P k w
    Γ ⊢[PRAAx] lt z (modulus D*modulus D) ⋏
      distanceBounded (qmul s (value w one u v))
        (qadd (embed (observedShift false d P k x D z u v))
          (qmul w (embed (observedShift true d P k x D z u v))))
        (zabs (numerator true P k x*v)) (D*(num 4*E)) := by
  intro P x D w z s
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ b
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _
    (TerminalVacuumFourierShiftDenominator.denominator_positive M P hM hP) hP
  have first := original_address false d M P X G Z j k u v hM hP
  have second := original_address true d M P X G Z j k u v hM hP
  have e := qadd_congr (embed_congr first.andE₂) (qmul_congr (.eqRefl w) (embed_congr second.andE₂))
  have matrix := literal_coordinate d p b M X G Z j k hM hk
  have close := TerminalVacuumFourierPeriodProduct.observed_product d p D E
    (numerator false P k x) (numerator true P k x) u v hd class7 hD hE late
  exact .andI first.andE₁ (distance_congr (qmul_congr matrix.eqSymm (.eqRefl _)) e (.eqRefl _) (.eqRefl _) close)

#print axioms matrix_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierPeriodObservation
