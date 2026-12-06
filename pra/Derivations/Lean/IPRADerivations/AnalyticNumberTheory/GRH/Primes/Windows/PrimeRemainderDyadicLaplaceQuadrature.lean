import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceLogNode
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceExponentialRepresentative
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceMoments

/-! A literal positive Laplace quadrature at dyadic cutoff nodes.
The dyadic panel width and logarithmic Jacobian give the factor 1/a
at the node a/b. Its log coordinate uses the same original harmonic
suffix as the stored signed prime remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicLaplaceQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_multiply positiveTerms)
open GaussianRationalHorner (canonical qmul qmul_canonical)
open PrimeRemainderDyadicCutoffBound (meshFactor rightCutoff)
open PrimeRemainderDyadicLaplaceLogNode (logPoint log_positive)
open PrimeRemainderFractionalCenteredBound (fractionalDen fractionalPos fractionalNeg)
open PrimeRemainderHarmonicBound (SmoothingData remainderDen remainderNeg remainderPos)
open PrimeRemainderPositiveLaplaceDensity (densityPoint dyadic_density_from_near)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Grid where
  source : SmoothingData
  offset : PTm 1
  gridClock : PTm 1
  logClock : PTm 1
  nearOrder : PTm 1
  centerNeg : PTm 1
  centerPos : PTm 1
  barrierClock : PTm 1
  kernelClock : PTm 1
  kernelNumerator : PTm 1
  kernelDenominator : PTm 1
  shiftNumerator : PTm 1
  shiftDenominator : PTm 1

def nodeDen (g : Grid) (x : PTm n) : PTm n := unit (scalarAt g.gridClock x)
def nodeNum (g : Grid) (i x : PTm n) : PTm n := nodeDen g x+(scalarAt g.offset x+i)
def integerCutoff (g : Grid) (i x : PTm n) : PTm n := rightCutoff (nodeNum g i x) (nodeDen g x)
def meshScale (g : Grid) (x : PTm n) : PTm n := meshFactor (scalarAt g.logClock x) (scalarAt g.gridClock x)

def density (g : Grid) (i x : PTm n) : PTm n :=
  let a := nodeNum g i x
  let b := nodeDen g x
  let j := scalarAt g.nearOrder x
  let w := succ (j+succ j)
  let P := fractionalPos g.source a b (integerCutoff g i x) x (scalarAt g.centerNeg x)
  let N := fractionalNeg g.source a b (meshScale g x) x (scalarAt g.centerPos x)
  let Q := fractionalDen g.source a x
  densityPoint a b j w (unit (scalarAt g.barrierClock x)) P N Q

def kernel (g : Grid) (i x : PTm n) : PTm n :=
  PrimeRemainderPositiveLaplaceExponentialRepresentative.sample (scalarAt g.kernelClock x)
    (nodeNum g i x) (nodeDen g x) (scalarAt g.kernelNumerator x) (scalarAt g.kernelDenominator x)

def weight (g : Grid) (i x : PTm n) : PTm n :=
  qmul (density g i x) (qmul (radiusPoint one (nodeNum g i x)) (kernel g i x))

def argument (g : Grid) (i x : PTm n) : PTm n :=
  qmul (radiusPoint (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x))
    (logPoint (nodeNum g i x) (nodeDen g x) (meshScale g x) (scalarAt g.source.horizon x))

def sourceReady (g : Grid) (x : PTm n) : Fm PTm n :=
  le (scalarAt g.gridClock x) (scalarAt g.logClock x) ⋏
    le one (scalarAt g.source.modulus x) ⋏ le one (scalarAt g.shiftDenominator x) ⋏
    (scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (scalarAt g.logClock x))

def nearAt (g : Grid) (i x : PTm n) : Fm PTm n :=
  let k := integerCutoff g i x
  let h := atCutoff g.source
  let y := pairT k x
  let R := monus (remainderPos h y (scalarAt g.centerNeg x)) (remainderNeg h y (scalarAt g.centerPos x))
  let D := remainderDen h y
  let t := succ (scalarAt g.nearOrder x)
  le k (scalarAt g.source.cutoff x) ⋏ le (pw k t*pw R (two*t)) (pw D (two*t)*k)

/-- Each row of the literal dyadic Laplace weight and Taylor argument
is a nonnegative canonical rational, using the exact near bound at its
ordinary integer ceiling. -/
theorem positive_row (g : Grid) (i x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearAt g i x) :
    Γ ⊢[PRAAx] positive (weight g i x) ⋏ canonical (weight g i x) ⋏
      positive (argument g i x) ⋏ canonical (argument g i x) := by
  let a := nodeNum g i x
  let q := scalarAt g.kernelClock x
  let v := scalarAt g.gridClock x
  let p := scalarAt g.logClock x
  let j := scalarAt g.nearOrder x
  let u := scalarAt g.barrierClock x
  let cneg := scalarAt g.centerNeg x
  let cpos := scalarAt g.centerPos x
  have ha : Γ ⊢[PRAAx] le (unit v) a := le_add_right _ _
  have den := dyadic_density_from_near g.source a v p j x cneg cpos (unit u) ha hs.andE₁
    hs.andE₂.andE₁ (unit_positive u) hs.andE₂.andE₂.andE₂ hn.andE₁ hn.andE₂
  have hd : Γ ⊢[PRAAx] positive (density g i x) := den.andE₂.andE₁
  have jac := actual_positive_fraction one a (le_trans (unit_positive (Γ := Γ) v) ha)
  have exp : Γ ⊢[PRAAx] positive (kernel g i x) :=
    PrimeRemainderPositiveLaplaceExponentialRepresentative.sample_positive q a (nodeDen g x)
      (scalarAt g.kernelNumerator x) (scalarAt g.kernelDenominator x)
  have shift := actual_positive_fraction (scalarAt g.shiftNumerator x) (scalarAt g.shiftDenominator x) hs.andE₂.andE₂.andE₁
  have harg := log_positive (Γ := Γ) a (nodeDen g x) (meshScale g x) (scalarAt g.source.horizon x)
  exact .andI (positive_multiply _ _ hd (positive_multiply _ _ jac exp))
    (.andI (qmul_canonical _ _) (.andI (positive_multiply _ _ shift harg) (qmul_canonical _ _)))

def weightBody (g : Grid) : PTm 2 := weight g (var 0) (var 1)
def argumentBody (g : Grid) : PTm 2 := argument g (var 0) (var 1)
def nearRows (g : Grid) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ nearAt g (var 0) (Syn.shift x))

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (s : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt s x) = scalarAt s (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

ipra_subst sourceReady [subst_scalarAt,GammaEulerConstantName.mesh,GammaEulerConstantName.unit]

theorem weight_body_at (g : Grid) (i x : PTm n) :
    inst2 (weightBody g) i x = weight g i x := by
  simp [inst2,weightBody,weight,density,kernel,nodeDen,nodeNum,integerCutoff,meshScale,subst_scalarAt,
    densityPoint,PrimeRemainderPositiveLaplaceDensity.gap,fractionalPos,fractionalNeg,fractionalDen,
    PrimeRemainderFractionalHarmonicLog.fractionalLog,PrimeRemainderRationalCutoffMonotonicity.numerator,
    PrimeRemainderDyadicCutoffBound.meshFactor,rightCutoff,PrimeRemainderPositiveLaplaceExponentialRepresentative.sample,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.data,PrimeRemainderPositiveLaplaceRationalExponential.subst_data]

theorem argument_body_at (g : Grid) (i x : PTm n) :
    inst2 (argumentBody g) i x = argument g i x := by
  simp [inst2,argumentBody,argument,logPoint,nodeDen,nodeNum,meshScale,subst_scalarAt,
    PrimeRemainderFractionalHarmonicLog.fractionalLog,PrimeRemainderDyadicCutoffBound.meshFactor]

/-- The complete original dyadic grid now supplies the two positivity
formulas consumed by the existing finite Laplace moment transposition. -/
theorem positive_grid (g : Grid) (N x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hn : Γ ⊢[PRAAx] nearRows g N x) :
    Γ ⊢[PRAAx] positiveTerms (weightBody g) N x ⋏ positiveTerms (argumentBody g) N x := by
  have shifted : Γ.map Fm.shift ⊢[PRAAx] sourceReady g (Syn.shift x) := by
    simpa only [Fm.shift,subst_sourceReady,Syn.shift] using hs.shift
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have index : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have near : Δ ⊢[PRAAx] nearAt g (var 0) (Syn.shift x) := hn.allOpen.wk.impE index
  have row := positive_row g (var 0) (Syn.shift x) shifted.wk near
  exact .andI (.allI (.impI (by simpa only [weight_body_at] using row.andE₁)))
    (.allI (.impI (by simpa only [argument_body_at] using row.andE₂.andE₂.andE₁)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicLaplaceQuadrature
