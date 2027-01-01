import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianMatrixRows
import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianSignedJetCofinal

/-! # Rectangular operators on the signed Gaussian grid

The same query precision pays for the scalar majorant of every
operator, independently of the input and output dimensions. The
remaining pointwise tests concern the actual signed nodes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianGridMatrix

open_ipra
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
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matScale)
open GaussianComplexMass (densityF densityPoint componentClock)
open GaussianMassReserve (precision)
open GaussianScale (scaleNumerator)
open GaussianTensorMass (axisF axisPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The finite grid and common normalization used by every matrix entry. -/
structure Grid (n : ℕ) where
  mesh : PTm n
  span : PTm n
  denominator : PTm n
  factor : PTm n

def Grid.size (q : Grid n) (J : PTm n) := pw (two*q.mesh) (two*J)

def Grid.sample (q : Grid n) (F : PTm 2) (J y m r : PTm n) :=
  matScale q.factor (matrixSum F (q.size J) y m r) m r

def grid (H J k extra xπ : PTm n) : Grid n :=
  let t := k+two
  let D := two*J
  let p := GaussianGridClock.precision D t+extra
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
  ⟨M,C,E,qmul S W⟩

theorem grid_positive (H J k extra xπ : PTm n) :
    let q := grid H J k extra xπ
    Γ ⊢[PRAAx] le one q.mesh ⋏ le one q.denominator :=
  .andI (GaussianCompactRiemannName.mesh_positive _ _ _) (GaussianCoefficientNameBounds.unit_positive _)

theorem operator_bound (F A B : PTm 2) (H J k extra x xπ y m r R : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R) :
    let q := grid H J k extra xπ
    (Γ ⊢[PRAAx] tests F A B H (two*J) q.mesh q.span q.denominator m r R y x) →
    (Γ ⊢[PRAAx] squaredGain (q.sample F J y m r) m r
      (multiply R (squaredTolerance (pw H J*unit k+one) (unit k)))) := by
  intro q test
  ipra_rcases rows test as ⟨pos,each,radial⟩
  exact squaredGain_scaledSum hr pos each
    (GaussianSignedJetCofinal.observed (embedBody (fraction A B)) A B
      H J k extra x xπ hH radial)

#print axioms grid_positive
#print axioms operator_bound

end LeanProofs.IPRA.Analysis.GaussianGridMatrix
