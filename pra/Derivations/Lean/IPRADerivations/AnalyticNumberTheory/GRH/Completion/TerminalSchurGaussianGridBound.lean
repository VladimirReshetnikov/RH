import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianNodeGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianMatrixObservation

/-! # Integrated gain of the normalized filling action

The mass reserve depends on the number of complex coordinates
and the splitting parameter. The degree of the determinant action
and the scalar approximation precision do not affect this reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianFastValueCut (exponent)
open GaussianMatrixEnergy (squaredGain matrixSum)
open GaussianNameArithmetic (multiplyModulus)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (squaredTolerance)
open GaussianRationalReciprocal (power)
open GaussianRationalRiemannRefinement (weight)
open RationalArithmetic (multiply)
open SpreadCodedMatrixAlgebra (matScale)
open TerminalSchurGaussianComplexMass (densityF densityPoint componentClock)
open TerminalSchurGaussianMassReserve (precision)
open TerminalSchurGaussianScale (scaleNumerator)
open TerminalSchurGaussianTensorMass (axisF axisPoint)

open GaussianFillingAction (coordinateCount dimensions assignedDimensions radialFactor radialFactor_nonnegative)
open GaussianRadialSplit (scale scale_positive)
open ComplexLogarithmRemainder (normSq)
open SpreadMassFibers (covers)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {D F d M y N v B L T U : PTm n} {g σ τ : PTm 2}

theorem grid_bound (k extra p xπ : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (hf : Γ ⊢[PRAAx] dimensions F M N)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (ht : Γ ⊢[PRAAx] le one T) (hu : Γ ⊢[PRAAx] le one U) (hl : Γ ⊢[PRAAx] le one L)
    (hb : Γ ⊢[PRAAx] le one B)
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ (coordinateCount F M) v)
    (scalar : Γ ⊢[PRAAx] le (normSq v * U) (T * (B*B))) :
    let H := scale L
    let J := coordinateCount F M
    let m := retainedFillingCount D d
    let R := radialFactor g D d M N y T U L
    let t := k+two
    let axes := two*J
    let pr := TerminalSchurGaussianGridClock.precision axes t+extra
    let s := precision H J t
    let a := unit s
    let b := scaleNumerator H s
    let j := componentClock a b J xπ pr
    let u := exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) j
    let clk := GaussianEvenMomentWholeLine.clock u
    let w := GaussianEvenMomentWholeLine.count clk zero (a*a) (b*b)
    let C := GaussianEvenMomentWholeLine.span clk zero (a*a) (b*b)
    let E := GaussianEvenMomentWholeLine.lowerDenominator clk zero (a*a) (b*b)
    let S := power (ap2 densityF j (densityPoint xπ)) J
    let W := power (weight C E w) axes
    let nn := pw (two*w) axes
    let args := parameters D F d M y v B E L p w C
    Γ ⊢[PRAAx] squaredGain (matScale (qmul S W) (matrixSum (matrixBody g σ) nn args m m) m m) m m
      (multiply R (squaredTolerance (pw H J*unit k+one) (unit k))) := by
  intro H J m R t axes pr s a b j u clk w C E S W nn args
  have hw : Γ ⊢[PRAAx] le one w := GaussianCompactRiemannName.mesh_positive _ _ _
  have he : Γ ⊢[PRAAx] le one E := GaussianCoefficientNameBounds.unit_positive _
  exact TerminalSchurGaussianMatrix.operator_bound (matrixBody g σ) topBody denBody
    H J k extra args xπ args m m R (scale_positive L)
    (radialFactor_nonnegative g D d M N y T hu hl)
    (grid_tests p C hd hn hf c h ht hu hl hb he hw inverse scalar)

#print axioms grid_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianNode
