import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerIncrementEulerHead

/-!
# The finite Euler head on a dyadic mesh

The mesh is `b = 2^β`. For an accuracy `σ` and a gap `g` the auxiliary parameters of
`PrimeWindowTowerIncrementEulerHead.euler_head_against_derivative_quotient` are chosen as follows:

* the fine precision is `meshPrecision σ β = σ + β + 3`, so that `8·b·2^σ = 2^s`;
* the auxiliary cutoff is `Y = 2^B` with `B = cutoffExponent σ β g`, the sum of the exponents of
  the two gap floors `stage (tailIndex s zero g) zero g` and `stage (tailIndex σ one g) one g`;
* the retiming clock is `v = s`.

`euler_head_on_dyadic_mesh`: at a vertex of the mesh `1/2^β` with gap `g` where the scheduled
Taylor value `V` is at least `1/G`, the finite Euler head at a cutoff above the floors is within

    2·G·errorNumerator X l p E / errorDenominator l p E + (14·G + 8·derivativeCap q J·G²) / 2^σ

of `-V' / V`, provided

    16·(1+B)³·2^σ ≤ 2^β                                    (`mesh`),
    magnitude q J·(outerNumerator J)³·2^σ ≤ 2^β            (`taylor`),

the clocks `floor`, `p`, `l` are at least `clockFloor σ s (2^β)`, `2·β ≤ p`,
`characterClock p ≤ c` and `clock s ≤ k`. Since `B` is an affine function of `β` whose slope is
`g`, the hypothesis `mesh` holds for all sufficiently large `β`.

The statement is conditional on the lower bound `guard` for the scheduled value and on the listed
inequalities; it has no other hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalLowerBounds (lower)
open GaussianRationalQuotientPerturbation (quotient)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage)
open RawCharacterFractionalLogWeight (stride)
open RetainedTaylorDegreeBudget (outerNumerator magnitude)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerProduct (errorDenominator errorNumerator eulerHead threshold)
open PrimeWindowTowerIncrementEulerHead (clockFloor euler_head_against_derivative_quotient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The precision of the value comparison on the mesh `1/2^β` at the accuracy `σ`. -/
def meshPrecision (σ β : PTm n) : PTm n := σ+β+num 3

/-- The binary exponent of the auxiliary cutoff: the sum of the exponents of the two gap floors. -/
def cutoffExponent (σ β g : PTm n) : PTm n :=
  tailIndex (meshPrecision σ β) zero g*stride zero g+tailIndex σ one g*stride one g

/-- `8·2^β·2^σ = 2^(σ+β+3)`. -/
theorem mesh_precision_unit (σ β : PTm n) :
    Γ ⊢[PRAAx] unit (meshPrecision σ β) ≐ num 8*unit β*unit σ :=
  (pw_add two (σ+β) (num 3)).eqTrans
    ((congrMul (pw_add two σ β) (pw_numeral 2 3)).eqTrans
      (show Γ ⊢[PRAAx] (unit σ*unit β)*num 8 ≐ num 8*unit β*unit σ by ipra_ring))

/-- **The finite Euler head on a dyadic mesh.** With the precision, the auxiliary cutoff and the
retiming clock chosen as functions of the accuracy `σ`, the mesh exponent `β` and the gap `g`, the
finite Euler head is close to the negative logarithmic derivative of the scheduled table at every
vertex with gap `g` at which the scheduled value is bounded below. -/
theorem euler_head_on_dyadic_mesh (σ β X E q o J k a g H j c l floor p G : PTm n)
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
    (mesh : Γ ⊢[PRAAx] le
      (num 16*(one+cutoffExponent σ β g)*(one+cutoffExponent σ β g)*(one+cutoffExponent σ β g)*
        unit σ) (unit β))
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
      (errorDenominator l p E*unit σ) := by
  intro b K z
  let s := meshPrecision σ β
  let B := cutoffExponent σ β g
  let Y := unit B
  let W := unit σ
  let F := clockFloor σ s b
  have hb := unit_positive (Γ := Γ) β
  have hW := unit_positive (Γ := Γ) σ
  have hσs : Γ ⊢[PRAAx] le σ s := le_trans (le_add_right σ β) (le_add_right (σ+β) (num 3))
  have hβs : Γ ⊢[PRAAx] le β s := le_trans (le_add_left β σ) (le_add_right (σ+β) (num 3))
  have hY0 : Γ ⊢[PRAAx] le (stage (tailIndex s zero g) zero g) Y := unit_monotone (le_add_right _ _)
  have hY1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) Y := unit_monotone (le_add_left _ _)
  have hsF : Γ ⊢[PRAAx] le s F :=
    le_trans (le_trans (le_succ_self s) (le_add_right (succ s) _))
      (le_add_left (observationClock s zero b) _)
  have value : Γ ⊢[PRAAx] le (num 8*b*W) (unit s) :=
    le_congr (.eqRefl _) (mesh_precision_unit σ β).eqSymm (le_refl _)
  have linear : Γ ⊢[PRAAx] le (num 16*(one+B)*W) b :=
    le_trans (le_of_eq_add (d := num 16*W*(one+B)*(B*B+two*B)) (by ipra_ring)) mesh
  have meshB : Γ ⊢[PRAAx] le (num 16*(B*B)*(one+B)*W) b :=
    le_trans (le_of_eq_add (d := num 16*W*(one+B)*(two*B+one)) (by ipra_ring)) mesh
  have retimeB : Γ ⊢[PRAAx] le ((two*(B+num 6))*(one+B)*W) (unit s) :=
    le_trans
      (le_trans
        (le_of_eq_add (d := W*(one+B)*(num 16*B*B+num 30*B+num 4)) (by ipra_ring)) mesh)
      (unit_monotone hβs)
  have hBb : Γ ⊢[PRAAx] le B b :=
    le_trans (le_of_eq_add (d := num 16+num 15*B) (by ipra_ring : Γ ⊢[PRAAx]
      num 16*(one+B) ≐ B+(num 16+num 15*B)))
      (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left (num 16*(one+B)) hW)) linear)
  have phase : Γ ⊢[PRAAx] le (num 16*(one+B)*b*W) (unit p) :=
    le_trans (le_congr (by ipra_ring) (pw_add two β β).eqSymm (mul_le_mul_right b linear))
      (unit_monotone hpβ)
  exact euler_head_against_derivative_quotient σ s X Y E q o J k a b g H j c l floor p s B G hq
    ho hb ha hr hj hH hE hg hgb hgap hσs hXE hX0 hX1 hY0 hY1 (le_refl Y) hBb hc hfloor hp
    (le_trans (le_trans (le_add_left (observationClock σ one b) (observationClock σ zero b))
      (le_add_right _ (observationClock s zero b))) hl)
    hk (le_trans hsF hp) (le_trans hsF hl) meshB phase retimeB value taylor hG hs guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerIncrementMesh
