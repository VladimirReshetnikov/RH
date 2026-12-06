import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicCutoffBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceBarrier
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound

/-! Each dyadic sample of the positive Laplace density uses the exact
signed fractional remainder below a certified rational power barrier. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceDensity

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical ofGaussian_canonical positive_product represents)
open PrimeRemainderDyadicCutoffBound (dyadic_fractional_power_budget meshFactor rightCutoff)
open PrimeRemainderFractionalCenteredBound (fractionalDen fractionalPos fractionalNeg)
open PrimeRemainderHarmonicBound (SmoothingData remainderDen remainderNeg remainderPos)
open PrimeRemainderPositiveLaplaceBarrier (barrier signed_remainder_below_barrier)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clear the signed barrier-minus-remainder comparison at one sample. -/
def gap (a b j w D P N Q : PTm n) : PTm n :=
  monus (Q*barrier a b j w D+D*N) (D*P)

/-- The actual dyadic evaluation of the barrier-minus-remainder density,
including the `a/b` factor from the change of variables `y=exp v`. -/
def densityPoint (a b j w D P N Q : PTm n) : PTm n :=
  radiusPoint (a*gap a b j w D P N Q) (b*D*Q)

/-- The numerator coded by the truncated difference is the actual
signed difference under the checked fractional power budget. -/
theorem density_readback (a b j s D P N Q : PTm n)
    (ha : Γ ⊢[PRAAx] le b a) (hb : Γ ⊢[PRAAx] le one b)
    (hD : Γ ⊢[PRAAx] le one D) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] le (pw a j*pw (monus P N) (succ s)) (pw b j*pw (two*Q) (succ s))) :
    let w := succ s
    let G := gap a b j w D P N Q
    let z := densityPoint a b j w D P N Q
    Γ ⊢[PRAAx] (Q*barrier a b j w D+D*N ≐ D*P+G) ⋏ positive z ⋏ canonical z ⋏
      represents z (radiusNumerator (a*G)) (b*D*Q) := by
  intro w G z
  have sign := signed_remainder_below_barrier a b j s D P N Q ha hb h
  have den := positive_product _ _ (positive_product _ _ hb hD) hQ
  exact .andI (eq_add_of_le (le_congr (.eqRefl _) (add_comm _ _) sign)) (.andI (actual_positive_fraction _ _ den)
    (.andI (ofGaussian_canonical _ _ den) (radius_represents _ _ den)))

/-- Supply the exact signed density identity and nonnegative canonical
sample from the ordinary integer near bound at the computed cutoff. -/
theorem dyadic_density_from_near (data : SmoothingData) (a v p j x cneg cpos D : PTm n)
    (ha : Γ ⊢[PRAAx] le (unit v) a) (hp : Γ ⊢[PRAAx] le v p)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus x)) (hD : Γ ⊢[PRAAx] le one D)
    (mesh : Γ ⊢[PRAAx] scalarAt data.mesh x ≐ GammaEulerConstantName.mesh p) :
    let b := unit v
    let k := rightCutoff a b
    let g := atCutoff data
    let y := pairT k x
    let I := remainderDen g y
    let E := monus (remainderPos g y cneg) (remainderNeg g y cpos)
    let m := meshFactor p v
    let P := fractionalPos data a b k x cneg
    let N := fractionalNeg data a b m x cpos
    let Q := fractionalDen data a x
    let t := succ j
    let w := succ (j+succ j)
    let G := gap a b j w D P N Q
    let z := densityPoint a b j w D P N Q
    (Γ ⊢[PRAAx] le k (scalarAt data.cutoff x)) →
    (Γ ⊢[PRAAx] le (pw k t*pw E (two*t)) (pw I (two*t)*k)) →
    (Γ ⊢[PRAAx] (Q*barrier a b j w D+D*N ≐ D*P+G) ⋏ positive z ⋏ canonical z ⋏
      represents z (radiusNumerator (a*G)) (b*D*Q)) := by
  intro b k g y I E m P N Q t w G z hK near
  have hb := unit_positive (Γ := Γ) v
  have hQ : Γ ⊢[PRAAx] le one Q :=
    positive_product _ _ (positive_product _ _
      (positive_product _ _ (totient_positive _ hq) (le_trans hb ha)) (GammaEulerMesh.factorial_positive _))
      (GammaEulerMesh.factorial_positive _)
  have power := dyadic_fractional_power_budget data a v p j x cneg cpos ha hp hq mesh hK near
  have exp : Γ ⊢[PRAAx] two*t ≐ w := by dsimp only [w,t]; ipra_ring
  have changed : Γ ⊢[PRAAx] le (pw a j*pw (monus P N) (succ (j+succ j)))
      (pw b j*pw (two*Q) (succ (j+succ j))) :=
    le_congr (congrMul (.eqRefl _) (congrAp2 powF exp (.eqRefl _)))
      (congrMul (.eqRefl _) (congrAp2 powF exp (.eqRefl _))) power
  exact density_readback a b j (j+succ j) D P N Q ha hb hD hQ changed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceDensity
