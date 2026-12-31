import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianMatrixRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedJetCofinal

/-! # Rectangular operators on the signed Gaussian grid

The same query precision pays for the scalar majorant of every
operator, independently of the input and output dimensions. The
remaining pointwise tests concern the actual signed nodes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (fraction)
open GaussianFastValueCut (exponent)
open GaussianMatrixEnergy (squaredGain matrixSum squaredGain_scaledSum)
open GaussianNameArithmetic (multiplyModulus)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (squaredTolerance)
open GaussianRationalReciprocal (power)
open GaussianRationalRiemannRefinement (weight)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalGaussianRealPart (embedBody)
open SpreadCodedMatrixAlgebra (matScale)
open TerminalSchurGaussianComplexMass (densityF densityPoint componentClock)
open TerminalSchurGaussianMassReserve (precision)
open TerminalSchurGaussianScale (scaleNumerator)
open TerminalSchurGaussianTensorMass (axisF axisPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem operator_bound (F A B : PTm 2) (H J k extra x xπ y m r R : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R) :
    let t := k+two
    let D := two*J
    let p := TerminalSchurGaussianGridClock.precision D t+extra
    let s := precision H J t
    let a := unit s
    let b := scaleNumerator H s
    let j := componentClock a b J xπ p
    let u := exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) j
    let v := GaussianEvenMomentWholeLine.clock u
    let M := GaussianEvenMomentWholeLine.count v zero (a*a) (b*b)
    let C := GaussianEvenMomentWholeLine.span v zero (a*a) (b*b)
    let E := GaussianEvenMomentWholeLine.lowerDenominator v zero (a*a) (b*b)
    let S := power (ap2 densityF j (densityPoint xπ)) J
    let W := power (weight C E M) D
    let N := pw (two*M) D
    (Γ ⊢[PRAAx] tests F A B H D M C E m r R y x) →
    (Γ ⊢[PRAAx] squaredGain (matScale (qmul S W) (matrixSum F N y m r) m r) m r
      (multiply R (squaredTolerance (pw H J*unit k+one) (unit k)))) := by
  intro t D p s a b j u v M C E S W N test
  ipra_rcases rows test as ⟨pos,each,radial⟩
  exact squaredGain_scaledSum hr pos each
    (TerminalSchurGaussianSignedJetCofinal.observed (embedBody (fraction A B)) A B
      H J k extra x xπ hH radial)

#print axioms operator_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMatrix
