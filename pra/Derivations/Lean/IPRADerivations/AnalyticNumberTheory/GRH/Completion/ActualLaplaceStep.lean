import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotBox

/-!
# One continuation step and the finite contradiction on the actual prime-remainder quadrature

`FinitePolePilotDisk.disk_agreement_at`, `FinitePolePilotBox.transform_bound` and
`FinitePolePilotBox.witness_contradiction` are instantiated at the weight and argument programs
`weightBody g`, `argumentBody g` of the dyadic Laplace quadrature of the prime remainder
(`PrimeRemainderDyadicLaplaceQuadrature`). The programs fit the pilot without re-indexing.

Notation: `F_N` is the Taylor polynomial of degree `d` of the actual quadrature over its first
`N` nodes at the datum `x` (`buffer (weightBody g) (argumentBody g) d N x`), `C` a germ
polynomial, and for a germ cap `B` and a target accuracy `k`

  `stepClock B k = inputPrecision (3(B+1)) (clock (3(B+1)) k 8)`,
  `stepTail B k = stepClock B k + binaryLength (4(B+1)) + 1`,
  `stepDegree B k = 2 · stepTail B k`,
  `stepPrecision B k = 4 (stepDegree B k + 1) + stepClock B k + 1`.

Proved, for free object variables:

* `actual_disk_agreement`: under `sourceReady g x` and `nearRows g (M+K) x`, the germ inputs
  (length and canonical coefficients of `C`, cap `|C| ≤ B` on `|z| ≤ 4`, agreement
  `|F_{M+K} - C| ≤ 2^-p` on `|z| ≤ 1/8`), the far-node inequality
  `farNode g M x (32 · stepTail B k)` and the three clock inequalities `2 · stepTail B k ≤ d+1`,
  `4(d+1) ≤ p`, `stepClock B k + 1 ≤ p`: `|F_M - C| ≤ 2^-k` on `|z - 1/2| ≤ 1/8`.
* `clocked_disk_agreement`: the same at `d = stepDegree B k`, `p = stepPrecision B k`, where the
  three clock inequalities hold by construction and are no longer hypotheses.
* `actual_transform_bound`: under `sourceReady`, `nearRows`, the germ inputs and `4(d+1) ≤ p`,
  the phase-modulated quadrature of the short window is at most `2(B+1)` for every phase program
  of norm at most one.
* `actual_witness_contradiction`, `tight_witness_contradiction`: a certified lower bound
  `2(B+1)+1` for one phase-modulated quadrature then derives every formula; the second form
  takes the agreement at the least admissible precision `4(d+1)` and has no clock hypothesis.

Positivity of the weights and of the Taylor arguments is not a hypothesis: it is
`PrimeRemainderDyadicLaplaceQuadrature.positive_grid`. The floor of the far arguments is
reduced to `farNode` by `ActualLaplaceFloor.argument_floor`.

Not proved here (every remaining hypothesis): `sourceReady g x`; `nearRows g (M+K) x` (the
one-sided bound for the prime remainder at the nodes); the four germ inputs `hC`, `hcan`, `germ`,
`initial`; the single integer inequality `farNode`; in the contradiction theorems the bound of
the phases `phaseBounds phase M x` and the lower bound `witness` of the pole test.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplaceStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength)
open ActualLaplaceFloor (farNode argument_floor)
open FinitePolePilotBox (phaseBody phaseBounds transform_bound witness_contradiction)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement disk_agreement_at)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows positive_grid sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderTwoRadiusChain (clock)
open PrimeRemainderTwoRadiusPropagation (inputPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The clock of one step -/

/-- The accuracy on the disk of radius `1/16` that eight shifts of the two-radius estimate need
for the target accuracy `2^-k`, at the germ cap `B`. -/
def stepClock (B k : PTm n) : PTm n := inputPrecision (num 3*(B+one)) (clock (num 3*(B+one)) k (num 8))

/-- The decay exponent of the tail between the two cutoffs. -/
def stepTail (B k : PTm n) : PTm n := stepClock B k+binaryLength (two*(two*(B+one)))+one

/-- A degree that satisfies the clock of the step. -/
def stepDegree (B k : PTm n) : PTm n := two*stepTail B k

/-- A precision of the initial agreement that satisfies the clock of the step at the degree
`stepDegree B k`. -/
def stepPrecision (B k : PTm n) : PTm n := num 4*succ (stepDegree B k)+succ (stepClock B k)

/-! ### One continuation step -/

/-- One finite continuation step on the actual quadrature. For every `v` with `|v| ≤ 1`:
`|F_M((4+v)/8) - C((4+v)/8)| ≤ 2^-k`. -/
theorem actual_disk_agreement (g : Grid) (M K d x C B p k v : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer (weightBody g) (argumentBody g) d (M+K) x) C p)
    (far : Γ ⊢[PRAAx] farNode g M x (num 32*stepTail B k))
    (hdeg : Γ ⊢[PRAAx] le (two*stepTail B k) (succ d))
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hprec : Γ ⊢[PRAAx] le (succ (stepClock B k)) p)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (buffer (weightBody g) (argumentBody g) d M x)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      (evaluate C (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) := by
  have positive := positive_grid g (M+K) x hs hn
  exact disk_agreement_at (weightBody g) (argumentBody g) M K d x C B p k v positive.andE₁ positive.andE₂
    hC hcan germ initial hv (argument_floor g M K x _ hs far) hdeg hpay hprec

/-- The continuation step at the degree and the precision computed by the clock: no order
relation between numerical parameters remains. -/
theorem clocked_disk_agreement (g : Grid) (M K x C B k v : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (stepDegree B k))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C (stepDegree B k) (succ (stepDegree B k)))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (stepDegree B k) (M+K) x) C (stepPrecision B k))
    (far : Γ ⊢[PRAAx] farNode g M x (num 32*stepTail B k))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (buffer (weightBody g) (argumentBody g) (stepDegree B k) M x)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      (evaluate C (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) :=
  actual_disk_agreement g M K (stepDegree B k) x C B (stepPrecision B k) k v hs hn hC hcan germ initial far
    (le_succ_self _) (le_add_right _ _) (le_congr (.eqRefl _) (add_comm _ _) (le_add_right _ _)) hv

/-! ### The finite transform bound and the contradiction -/

/-- The phase-modulated actual quadrature over the short window is at most `2(B+1)`. -/
theorem actual_transform_bound (g : Grid) (phase : PTm 2) (M K d x C B p : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer (weightBody g) (argumentBody g) d (M+K) x) C p)
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x) :
    Γ ⊢[PRAAx] bounded (sum (phaseBody phase (weightBody g) (argumentBody g)) M (pairT (succ d) x))
      (two*(B+one)) one := by
  have positive := positive_grid g (M+K) x hs hn
  exact transform_bound phase (weightBody g) (argumentBody g) M K d x C B p positive.andE₁ positive.andE₂
    hC hcan germ initial hpay hc

/-- The finite contradiction on the actual quadrature: a certified lower bound `2(B+1)+1` for
one phase-modulated quadrature of the short window derives every formula `φ`. -/
theorem actual_witness_contradiction (g : Grid) (phase : PTm 2) (M K d x C B p : PTm n) (φ : Fm PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer (weightBody g) (argumentBody g) d (M+K) x) C p)
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x)
    (witness : Γ ⊢[PRAAx] lower (sum (phaseBody phase (weightBody g) (argumentBody g)) M (pairT (succ d) x))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have positive := positive_grid g (M+K) x hs hn
  exact witness_contradiction phase (weightBody g) (argumentBody g) M K d x C B p φ positive.andE₁
    positive.andE₂ hC hcan germ initial hpay hc witness

/-- The contradiction with the agreement taken at the least admissible precision `4(d+1)`: no
order relation between numerical parameters remains. -/
theorem tight_witness_contradiction (g : Grid) (phase : PTm 2) (M K d x C B : PTm n) (φ : Fm PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g (M+K) x)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer (weightBody g) (argumentBody g) d (M+K) x) C (num 4*succ d))
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x)
    (witness : Γ ⊢[PRAAx] lower (sum (phaseBody phase (weightBody g) (argumentBody g)) M (pairT (succ d) x))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  actual_witness_contradiction g phase M K d x C B (num 4*succ d) φ hs hn hC hcan germ initial (le_refl _) hc
    witness

#print axioms actual_disk_agreement
#print axioms clocked_disk_agreement
#print axioms actual_witness_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualLaplaceStep
