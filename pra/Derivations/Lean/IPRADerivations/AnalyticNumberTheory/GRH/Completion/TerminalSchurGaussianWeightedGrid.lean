import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianNodeGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianWeightedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianMatrixObservation

/-! # A complex coefficient on the normalized grid

Record the squared gain as one fraction. Its numerator contains
the factorials, the scalar contribution and the mass reserve.
The observation and the coefficient share the grid word. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianFastValueCut (exponent)
open GaussianMatrixEnergy (squaredGain subst_squaredGain matrixSum scaledBody)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianFillingAction (heightSum rowFactor)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (scalarZero)
open RationalNonnegativePowers (fraction_multiply)
open RationalOrderLaws (product_nonneg)
open TerminalSchurGaussianMatrix (weights scaled_tests)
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

private theorem collect {P Q A Z r s O m : PTm n} (hq : Γ ⊢[PRAAx] le one Q)
    (hz : Γ ⊢[PRAAx] le one Z) (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] squaredGain O m m
      (multiply (multiply (fraction P Q) (fraction A Z)) (squaredTolerance r s))) :
    Γ ⊢[PRAAx] squaredGain O m m (fraction (P*A*(r*r)) (Q*Z*(s*s))) := by
  have eq := (RationalAlgebra.multiply_congr (fraction_multiply P Q A Z hq hz)
    (.eqRefl (squaredTolerance r s))).eqTrans
      (fraction_multiply (P*A) (Q*Z) (r*r) (s*s) (Common.one_le_mul _ _ hq hz)
        (Common.one_le_mul _ _ hs hs))
  ipra_rw [eq] at h using [subst_squaredGain]
  exact h

theorem weighted_grid (G : PTm 2) (k extra p xπ z P Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (hf : Γ ⊢[PRAAx] dimensions F M N)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (ht : Γ ⊢[PRAAx] le one T) (hu : Γ ⊢[PRAAx] le one U) (hl : Γ ⊢[PRAAx] le one L)
    (hb : Γ ⊢[PRAAx] le one B)
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ (coordinateCount F M) v)
    (scalar : Γ ⊢[PRAAx] le (normSq v * U) (T * (B*B))) :
    let H := scale L
    let J := coordinateCount F M
    let m := retainedFillingCount D d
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
    let inputs := pairT (pairT z args) (pairT m m)
    let O := matScale (qmul S W) (matrixSum (scaledBody (matrixBody g σ) G) nn inputs m m) m m
    let e := heightSum D d
    let r := pw H J*unit k+one
    (Γ ⊢[PRAAx] weights G nn z (fraction P Q)) →
      (Γ ⊢[PRAAx] squaredGain O m m (fraction
        (P*(rowFactor g D d M N y * pw (T*succ L) e)*(r*r))
        (Q*pw (U*L) e*(unit k*unit k)))) := by
  intro H J m t axes pr s a b j u clk w C E S W nn args inputs O e r bounds
  have hw : Γ ⊢[PRAAx] le one w := GaussianCompactRiemannName.mesh_positive _ _ _
  have he : Γ ⊢[PRAAx] le one E := unit_positive _
  have pos : Γ ⊢[PRAAx] rationalLE scalarZero (fraction P Q) :=
    fraction_order zero one _ _ (le_refl _) hq (by ipra_le!)
  exact collect hq (pw_one_le (Common.one_le_mul _ _ hu hl) e) (unit_positive k)
    (TerminalSchurGaussianMatrix.operator_bound (scaledBody (matrixBody g σ) G) topBody denBody
      H J k extra args xπ inputs m m (multiply (fraction P Q) (radialFactor g D d M N y T U L))
      (scale_positive L) (product_nonneg pos (radialFactor_nonnegative g D d M N y T hu hl))
      (scaled_tests (grid_tests p C hd hn hf c h ht hu hl hb he hw inverse scalar) bounds))

#print axioms collect
#print axioms weighted_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianNode
