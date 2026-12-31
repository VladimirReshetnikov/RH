import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExponential
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScaleCancellation
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianExponentialSumBound
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianFiniteExponentialLower

/-! # Cancelling growth with the reciprocal of a finite exponential sum

Write S for the partial exponential sum through degree K. Given a
mass bound X/Q ≤ (C/Z) · 2U/V, multiply the filling operator by
(a/b) / S(U/V). Its squared gain is bounded by the row factorial
coefficient times (C/Z)^D (a/b)^2. Both partial sums use the same K,
which need only be at least the diagram degree. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianFillingOccupancy (assigned)
open GaussianFiniteExponentialLower (top bottom subst_top subst_bottom numerator_positive
  denominator_positive bound)
open GaussianMatrixEnergy (squaredGain squaredGain_scale_ratio)
open GaussianPositiveExponentialProduct (bounded_double)
open GaussianRationalMetric (squaredTolerance)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open SpreadCodedMatrixAlgebra (matScale subst_matScale)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {D A E W d M y N z X Q C Z K U V B : PTm n} {g b : PTm 2}

def damping (P B U V K : PTm n) :=
  radiusPoint (P * bottom U V K) (B * top U V K)

def normalized (D A d P B U V K : PTm n) :=
  let k := retainedFillingCount D d
  matScale (damping P B U V K) (operator D A d) k k

ipra_subst damping
ipra_subst normalized

theorem growthFactor_nonnegative (g : PTm 2) (D d M N y C : PTm n)
    (hz : Γ ⊢[PRAAx] le one Z) :
    Γ ⊢[PRAAx] rationalLE scalarZero (growthFactor g D d M N y C Z) :=
  fraction_order zero one _ _ (le_refl _) (pw_one_le hz _) (by ipra_le!)

theorem squaredGain_normalized (P : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (he : Γ ⊢[PRAAx] dimensions E M N)
    (a : Γ ⊢[PRAAx] assigned g d M y A W) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (mass : Γ ⊢[PRAAx] energyTotals b E W M z)
    (hq : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] le one C)
    (hz : Γ ⊢[PRAAx] le one Z) (hb : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] le one V)
    (total : Γ ⊢[PRAAx] rationalLE (sum b M z) (fraction X Q))
    (degree : Γ ⊢[PRAAx] le (heightSum D d) K)
    (radius : Γ ⊢[PRAAx] le ((X*Z)*V) ((U+U)*(Q*C))) :
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (normalized D A d P B U V K) k k
      (multiply (growthFactor g D d M N y C Z) (squaredTolerance P B)) := by
  have den := denominator_positive (Γ := Γ) U V K
  have double := bounded_double hv den (bound U K hv)
  have gain := squaredGain_exponential hd hn he a h mass hq hc hz
    (Common.one_le_mul _ _ den den) hv total degree radius double
  exact squaredGain_scale_ratio P (numerator_positive U K hv) den hb
    (growthFactor_nonnegative g D d M N y C hz) gain

#print axioms subst_damping
#print axioms subst_normalized
#print axioms growthFactor_nonnegative
#print axioms squaredGain_normalized

end LeanProofs.IPRA.Analysis.GaussianFillingAction
