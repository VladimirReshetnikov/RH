import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerIncrementMeshThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealNewmanGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNonrealNewmanScale
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquareDecision

/-!
# The near-one guard for every nonprincipal character of a fixed-base level

The level is `q = M^e` with `2 ≤ M`, `4 ∣ M`, `2 ≤ e`, and `o < count q` is an ordinal of the
generated table of nonprincipal characters of the level. The point is a mesh vertex
`z = centeredVertex J S H i r`, the centered coordinate of `i/S + i·(r/S - H)`, in the disk of
radius `1/N` about `1`: `withinAxis S H i r N`, that is,
`N²·((i-S)² + (r-S·H)²) ≤ S²`.

* `scheduled_guard`: if `M^e ≤ N^A` and `guardThreshold M A ≤ N`, then at every stage
  `k ≥ guardStage M e o J S` the scheduled Taylor value `V = scheduled q o J k z` satisfies
  `|V| ≥ 1/N`, and the Horner derivative `V'` of the scheduled table satisfies `|V'/V| ≤ N`.
  The bounded scan `GeneratedCharacterSquareDecision.square_cases` decides whether the square of
  the character is principal; `PrimeWindowRealNewmanGuard.uniform_guard` is used in the first case
  and `PrimeWindowNonrealNewmanGuard.uniform_guard` with
  `PrimeWindowNonrealNewmanScale.threshold_cofinal` in the second.
* `euler_head_near_one`: `PrimeWindowTowerIncrementMeshThreshold.euler_head_beyond_mesh_threshold`
  at the vertices of the dyadic mesh `1/2^β` in that disk, with `G = N`. It has no hypothesis on
  the scheduled value; its hypotheses are inequalities between terms.

The threshold `guardThreshold M A` depends on the base and on the exponent only. The stage floor
`guardStage M e o J S` depends on the level, the ordinal, the chart `J` and the mesh `S`.

The two guards and the Euler-head comparison use the same chart `J`, the same vertex
`centeredVertex J S H i r` and the same table
`tableAt q o J k (coefficientPrecisionFor q J k)`. The real guard needs `H ≤ 8` where the
Euler-head comparison allows `H ≤ J + 8`; the statements here assume `H ≤ 8`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareSourceDigit)
open GeneratedCharacterSquareDecision (witness square_cases)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (canonical_pair qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalLowerBounds (lower)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (reciprocal)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RationalNormalForm (normalize_well_formed)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (tailIndex characterClock)
open RawCharacterFractionalLogTail (stage)
open RetainedAxisGridDistance (withinAxis distance_to_axis)
open RetainedTaylorDegreeBudget (outerNumerator magnitude)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerProduct (errorDenominator errorNumerator eulerHead threshold)
open PrimeWindowNonrealNewmanScale (exponentFloor threshold_cofinal)
open PrimeWindowTowerIncrementEulerHead (clockFloor)
open PrimeWindowTowerIncrementMesh (meshPrecision)
open PrimeWindowTowerIncrementMeshThreshold (meshThreshold euler_head_beyond_mesh_threshold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The threshold for the inverse radius `N` of the disk about `1`. It depends on the base `M`
and on the exponent `A` only. -/
def guardThreshold (M A : PTm n) : PTm n :=
  maximum (PrimeWindowRealNewmanGuard.threshold M) (succ (unit (exponentFloor A)))

/-- The floor for the stage of the scheduled Taylor table. -/
def guardStage (M e o J S : PTm n) : PTm n :=
  maximum (PrimeWindowRealScheduledLogDerivative.stageFloor M e J S)
    (PrimeWindowNonrealNewmanGuard.stageFloor (pw M e) o)

/-- If `2^F < N` then `F ≤ pred (binaryLength N)`. -/
theorem floor_le_pred_length (N F : PTm n) (h : Γ ⊢[PRAAx] lt (unit F) N) :
    Γ ⊢[PRAAx] le F (pred (binaryLength N)) := by
  let b := binaryLength N
  refine .orE (lt_or_le F b) ?_ ?_
  · have hb : (lt F b::Γ) ⊢[PRAAx] le one b := le_trans (Common.one_le_succ F) Prf.hyp0
    exact Order.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le hb) Prf.hyp0)
  · have upper : (le b F::Γ) ⊢[PRAAx] le N (unit F) :=
      le_trans (binary_length_correct N).andE₁ (unit_monotone Prf.hyp0)
    exact le_lt_absurd _ upper h.wk

/-- **The near-one guard.** For every ordinal `o < count (M^e)` and every mesh vertex in the disk
of radius `1/N` about `1`, where `M^e ≤ N^A` and `guardThreshold M A ≤ N`, the scheduled Taylor
value is at least `1/N` in absolute value and its logarithmic derivative is at most `N`. The
statement has no hypothesis on the character or on the scheduled value. -/
theorem scheduled_guard (M A e o J k S H i r N : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M e)))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hi₁ : Γ ⊢[PRAAx] le S (num 32*i)) (hi₂ : Γ ⊢[PRAAx] le i (num 4*S))
    (hr : Γ ⊢[PRAAx] lt r (two*(S*H)))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (near : Γ ⊢[PRAAx] withinAxis S H i r N)
    (hk : Γ ⊢[PRAAx] le (guardStage M e o J S) k) :
    let q := pw M e
    let z := centeredVertex J S H i r
    let V := scheduled q o J k z
    let D := GaussianRationalHornerDerivative.evaluate
      (tableAt q o J k (coefficientPrecisionFor q J k)) z
    Γ ⊢[PRAAx] lower V one N ⋏ bounded (qmul D (reciprocal V)) N one := by
  intro q z V D
  let w := witness q o
  have hq : Γ ⊢[PRAAx] le one q := pw_one_le (le_of_lt hM) e
  have hNpos : Γ ⊢[PRAAx] le one N :=
    le_trans (Common.one_le_succ _) (le_trans (maximum_right _ _) hN)
  have real := le_trans (maximum_left (PrimeWindowRealNewmanGuard.threshold M)
    (succ (unit (exponentFloor A)))) hN
  have nonreal : Γ ⊢[PRAAx] le (PrimeWindowNonrealNewmanGuard.threshold q) N :=
    threshold_cofinal q N A level
      (floor_le_pred_length N (exponentFloor A) (le_trans (maximum_right _ _) hN))
  have kReal := le_trans (maximum_left (PrimeWindowRealScheduledLogDerivative.stageFloor M e J S)
    (PrimeWindowNonrealNewmanGuard.stageFloor q o)) hk
  have kNonreal := le_trans (maximum_right
    (PrimeWindowRealScheduledLogDerivative.stageFloor M e J S)
    (PrimeWindowNonrealNewmanGuard.stageFloor q o)) hk
  have hz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have dist := distance_to_axis J S H i r N hS hNpos near
  refine .orE (square_cases q o) ?_ ?_
  · exact PrimeWindowRealNewmanGuard.uniform_guard M e o J k S H i r N hM.wk h4.wk he.wk ho.wk
      Prf.hyp0 hS.wk hH.wk hi₁.wk hi₂.wk hr.wk real.wk near.wk kReal.wk
  · let Δ := (lt w q ⋏ lt one (squareSourceDigit q o w))::Γ
    have h : Δ ⊢[PRAAx] lt w q ⋏ lt one (squareSourceDigit q o w) := Prf.hyp0
    exact PrimeWindowNonrealNewmanGuard.uniform_guard q o w J k z N hq.wk ho.wk h.andE₁ h.andE₂
      hz.wk nonreal.wk dist.wk kNonreal.wk

/-- **The finite Euler head near one.** At every vertex `a/2^β + i·(j/2^β - H)` of the dyadic mesh
that lies in the disk of radius `1/N` about `1` and has gap `g`, for every nonprincipal ordinal
`o < count (M^e)` of a level `M^e ≤ N^A` with `guardThreshold M A ≤ N`, the finite Euler head
`Σ_{t ≤ X} Λ(t)·χ_o(t)·t^(-s)` is within

    2·N·errorNumerator X l p E / errorDenominator l p E + (14·N + 8·derivativeCap q J·N²) / 2^σ

of `-V'/V`, the negative logarithmic derivative of the scheduled table. The hypotheses are
inequalities between terms and the two geometric conditions `gap` and `withinAxis`. -/
theorem euler_head_near_one (σ β X E M A e o J k a g H j c l floor p N : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M e)))
    (ha : Γ ⊢[PRAAx] lt (unit β) a) (hr : Γ ⊢[PRAAx] le a (num 4*unit β))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit β*H))) (hH : Γ ⊢[PRAAx] le H (num 8))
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
    (hkGuard : Γ ⊢[PRAAx] le (guardStage M e o J (unit β)) k)
    (large : Γ ⊢[PRAAx] le (meshThreshold σ g) β)
    (taylor : Γ ⊢[PRAAx] le
      (magnitude (pw M e) J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) (unit β))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (near : Γ ⊢[PRAAx] withinAxis (unit β) H a j N)
    (hs : Γ ⊢[PRAAx] le (num 8*N) (unit σ)) :
    let q := pw M e
    let b := unit β
    let K := cutoffClock X floor p a b j (b*H) b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (eulerHead q o c l K p a b j (b*H) b X)
      (quotient
        (qnegative (GaussianRationalHornerDerivative.evaluate
          (tableAt q o J k (coefficientPrecisionFor q J k)) z))
        (scheduled q o J k z))
      (((two*N)*errorNumerator X l p E)*unit σ+
        (num 7*(two*N)+derivativeCap q J*((two*N)*N*num 4))*errorDenominator l p E)
      (errorDenominator l p E*unit σ) := by
  intro q b K z
  have hb := unit_positive (Γ := Γ) β
  have hNpos : Γ ⊢[PRAAx] le one N :=
    le_trans (Common.one_le_succ _) (le_trans (maximum_right _ _) hN)
  have hi₁ : Γ ⊢[PRAAx] le b (num 32*a) :=
    le_trans (le_of_lt ha)
      (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a (Common.one_le_succ (num 31))))
  have guard := (scheduled_guard M A e o J k b H a j N hM h4 he ho hb hH hi₁ hr hj level hN near
    hkGuard).andE₁
  exact euler_head_beyond_mesh_threshold σ β X E q o J k a g H j c l floor p N
    (pw_one_le (le_of_lt hM) e) ho ha hr hj (le_trans hH (le_add_left (num 8) J)) hE hg hgb hgap
    hXE hX0 hX1 hc hfloor hp hpβ hl hk large taylor hNpos hs guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerGuard
