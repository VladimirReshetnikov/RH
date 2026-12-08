import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerIncrementMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.DyadicPolynomialBound

/-!
# An explicit threshold for the exponent of the dyadic mesh

The exponent `B = cutoffExponent σ β g` of the auxiliary cutoff is an affine function of the mesh
exponent `β`: `1 + B = g·β + meshConstant σ g`.

* `mesh_of_threshold`: for `β ≥ meshThreshold σ g` the mesh `2^β` dominates `16·(1+B)³·2^σ`.
  This is the hypothesis `mesh` of `PrimeWindowTowerIncrementMesh.euler_head_on_dyadic_mesh`.
* `euler_head_beyond_mesh_threshold`: the comparison of the finite Euler head with the negative
  logarithmic derivative of the scheduled table, on every dyadic mesh `1/2^β` with
  `β ≥ meshThreshold σ g` and `2^β ≥ magnitude q J·(outerNumerator J)³·2^σ`.

The threshold is

    meshThreshold σ g = meshConstant σ g + 2·(4+σ) + 2^(2·(g+1+24)),

where the last term is `DyadicPolynomialBound.threshold (g+1) 6`. It depends on the accuracy and
on the gap only.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementMeshThreshold

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalLowerBounds (lower)
open GaussianRationalQuotientPerturbation (quotient)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (tailIndex characterClock)
open RawCharacterFractionalLogTail (stage strideBudget)
open RawCharacterFractionalLogWeight (stride)
open RetainedTaylorDegreeBudget (outerNumerator magnitude)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerProduct (errorDenominator errorNumerator eulerHead threshold)
open PrimeWindowTowerIncrementEulerHead (clockFloor)
open PrimeWindowTowerIncrementMesh (meshPrecision cutoffExponent euler_head_on_dyadic_mesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The constant term of `1 + cutoffExponent σ β g` as an affine function of `β`. -/
def meshConstant (σ g : PTm n) : PTm n :=
  one+(σ+num 4+num 4*strideBudget zero g)*g+(succ σ+num 4*strideBudget one g)*(two*g)

/-- The threshold for the mesh exponent `β`. -/
def meshThreshold (σ g : PTm n) : PTm n :=
  meshConstant σ g+(num 4+σ)*two+DyadicPolynomialBound.threshold (succ g) (num 6)

/-- `1 + cutoffExponent σ β g = g·β + meshConstant σ g`. -/
theorem cutoff_exponent_affine (σ β g : PTm n) :
    Γ ⊢[PRAAx] one+cutoffExponent σ β g ≐ g*β+meshConstant σ g := by
  dsimp only [cutoffExponent,meshPrecision,meshConstant,tailIndex,stride]
  ipra_ring

/-- **The mesh hypothesis from a threshold.** For `β ≥ meshThreshold σ g` the mesh `2^β` is at
least `16·(1+B)³·2^σ`, where `B = cutoffExponent σ β g`. -/
theorem mesh_of_threshold (σ β g : PTm n) (large : Γ ⊢[PRAAx] le (meshThreshold σ g) β) :
    Γ ⊢[PRAAx] le
      (num 16*(one+cutoffExponent σ β g)*(one+cutoffExponent σ β g)*(one+cutoffExponent σ β g)*
        unit σ) (unit β) := by
  let T := one+cutoffExponent σ β g
  let W := unit σ
  let A := succ g
  let x := A*β
  let c := meshConstant σ g
  have hc : Γ ⊢[PRAAx] le c β :=
    le_trans (le_trans (le_add_right c _) (le_add_right (c+(num 4+σ)*two) _)) large
  have hσ : Γ ⊢[PRAAx] le ((num 4+σ)*two) β :=
    le_trans (le_trans (le_add_left ((num 4+σ)*two) c) (le_add_right (c+(num 4+σ)*two) _)) large
  have hA : Γ ⊢[PRAAx] le (DyadicPolynomialBound.threshold A (num 6)) β :=
    le_trans (le_add_left _ (c+(num 4+σ)*two)) large
  have hT : Γ ⊢[PRAAx] le T x :=
    le_congr (cutoff_exponent_affine σ β g).eqSymm (by dsimp only [x,A]; ipra_ring)
      (add_le_add_left (g*β) hc)
  have cube : Γ ⊢[PRAAx] pw x (num 3) ≐ x*x*x :=
    (pw_succ x two).eqTrans (congrMul (Common.pw_two x) (.eqRefl x))
  have six : Γ ⊢[PRAAx] pw (x*x*x) two ≐ pw x (num 6) :=
    (congrAp2 powF (.eqRefl two) cube.eqSymm).eqTrans
      ((pw_pow x (num 3) two).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl x)))
  have d1 : Γ ⊢[PRAAx] le (pw (x*x*x) two) (unit β) :=
    le_congr six.eqSymm (.eqRefl _) (DyadicPolynomialBound.dominates A (num 6) β hA)
  have e16 : Γ ⊢[PRAAx] num 16*W ≐ unit (num 4+σ) :=
    ((pw_add two (num 4) σ).eqTrans (congrMul (pw_numeral 2 4) (.eqRefl _))).eqSymm
  have d2 : Γ ⊢[PRAAx] le (pw (num 16*W) two) (unit β) :=
    le_congr ((congrAp2 powF (.eqRefl two) e16).eqTrans (pw_pow two (num 4+σ) two)).eqSymm
      (.eqRefl _) (pw_le_pw_exp Common.one_le_two hσ)
  have square : Γ ⊢[PRAAx] le (pw (num 16*W*(x*x*x)) two) (pw (unit β) two) :=
    le_congr (pw_mul_bases (num 16*W) (x*x*x) two).eqSymm (Common.pw_two (unit β)).eqSymm
      (Common.mul_le_mul d2 d1)
  have root : Γ ⊢[PRAAx] le (num 16*W*(x*x*x)) (unit β) := PowerCleared.pw_le_cancel square
  exact le_trans
    (le_congr (by dsimp only [T,W]; ipra_ring) (.eqRefl _)
      (mul_le_mul_left (num 16*W) (Common.mul_le_mul (Common.mul_le_mul hT hT) hT))) root

/-- **The finite Euler head beyond the mesh threshold.** On every dyadic mesh `1/2^β` with
`β ≥ meshThreshold σ g` and `2^β ≥ magnitude q J·(outerNumerator J)³·2^σ`, at every vertex with gap
`g` where the scheduled Taylor value `V` is at least `1/G`, the finite Euler head
`Σ_{n ≤ X} Λ(n)·χ(n)·n^(-s)` at a cutoff above the floors is within

    2·G·errorNumerator X l p E / errorDenominator l p E + (14·G + 8·derivativeCap q J·G²) / 2^σ

of `-V' / V`, where `V'` is the Horner derivative of the scheduled table. The statement is
conditional on the lower bound `guard` and on the listed inequalities for the cutoff and the
clocks. -/
theorem euler_head_beyond_mesh_threshold (σ β X E q o J k a g H j c l floor p G : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ha : Γ ⊢[PRAAx] lt (unit β) a) (hr : Γ ⊢[PRAAx] le a (num 4*unit β))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit β*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hE : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g (unit β))
    (hgap : Γ ⊢[PRAAx] gap g a (unit β))
    (hXE : Γ ⊢[PRAAx] le (threshold (unit β) E) X)
    (hX0 : Γ ⊢[PRAAx] le (stage (tailIndex σ zero (unit β)) zero (unit β)) X)
    (hX1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) X)
    (hc : Γ ⊢[PRAAx] le (characterClock p) c)
    (hfloor : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) floor)
    (hp : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) p)
    (hpβ : Γ ⊢[PRAAx] le (β+β) p)
    (hl : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) l)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (meshPrecision σ β)) k)
    (large : Γ ⊢[PRAAx] le (meshThreshold σ g) β)
    (taylor : Γ ⊢[PRAAx] le
      (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) (unit β))
    (hG : Γ ⊢[PRAAx] le one G) (hs : Γ ⊢[PRAAx] le (num 8*G) (unit σ))
    (guard : Γ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J (unit β) H a j)) one G) :
    let b := unit β
    let K := cutoffClock X floor p a b j (b*H) b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (eulerHead q o c l K p a b j (b*H) b X)
      (quotient
        (qnegative (GaussianRationalHornerDerivative.evaluate
          (tableAt q o J k (coefficientPrecisionFor q J k)) z))
        (scheduled q o J k z))
      (((two*G)*errorNumerator X l p E)*unit σ+
        (num 7*(two*G)+derivativeCap q J*((two*G)*G*num 4))*errorDenominator l p E)
      (errorDenominator l p E*unit σ) :=
  euler_head_on_dyadic_mesh σ β X E q o J k a g H j c l floor p G hq ho ha hr hj hH hE hg hgb hgap
    hXE hX0 hX1 hc hfloor hp hpβ hl hk (mesh_of_threshold σ β g large) taylor hG hs guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementMeshThreshold
