import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSourceDegree
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTestedPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedCyclicCaps
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicSpanning
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicDirect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisMeasurement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRotations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedIndex

/-! # Direct selection from two restricted moments and finite orbit tests

The same enumeration and inverse translations occur in the residue
bounds and in the spanning argument. The first restricted estimate
supplies the near-identity term used by the scalar count. The source
version charges once for the measured projected map before the
cyclic differences and the translations. The residue version uses a
restricted lift after the differences and charges the local index. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (rankFraction base)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram matTrace)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)
open TerminalJoinNearBound (baseLogNum baseLogDen translateCount)
open RationalIndependentColumns (isometries)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RootFreeGreedyRank (greedyStepCount199)
variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1)

open RationalCyclicAction (sourceProjection retained traceBound commuting periodic)
open RationalProjectedEnergy (leftAction preserves)
open Primes (prime)
open RationalProjectedEnergy (ProjectionData)
open RationalLocalClearing (clearCost localBudget)
open RationalIndependentColumns (columnCap imageCaps inside)

open RationalProjectedEnergy (OrbitTests)

open RationalCyclicAction (candidates product comparisonSection comparison_span scaled_columns)
open RationalProjectedEnergy (projected_inside)
open RationalLocalInversion (scaleMat scalarMat)

variable (U p q : PTm 2) (D D' : ProjectionData 1) (O : OrbitTests 1)
    (G H E F A T N m s v y w z f ℓ J R L α β Y C k : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hM : Γ ⊢[PRAAx] le one M) (width : Γ ⊢[PRAAx] le one s)
    (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z))
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G (matMul E F m m m) m) (tr : Γ ⊢[PRAAx] matTrace (matMul E F m m m) m ≐ natCode v)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (comm : Γ ⊢[PRAAx] preserves U (matMul E F m m m) N m y)
    (action : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (e : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s (succ z) f)
    (trace : Γ ⊢[PRAAx] traceBound T s (succ z) f s)
    (firstPlace : Γ ⊢[PRAAx] D.estimates U G H E A m s (base S n t) N y)
    (otherPlace : Γ ⊢[PRAAx] D'.estimates U G H F A m s (base S n t) N y)
    (ref : Γ ⊢[PRAAx] D.reference U G H A m s y)
    (orbit : Γ ⊢[PRAAx] O.check U q G H A N m s v (base S n t) y w)

include srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
  firstPlace otherPlace ref orbit

theorem tested_from_orbit
    (sub : Γ ⊢[PRAAx] inside U (matMul E F m m m) Y N m k y)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s)
      (matMul (matMul E F m m m) (matMul A (sourceProjection H T s f) m s s) m m s) m s)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    (caps : Γ ⊢[PRAAx] imageCaps (translateBlockBody U) J R L N m k (greedy199Param G zero Y m k y) α)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) ℓ R L N m k (greedy199Param G zero Y m k y) β) :
    let P := matMul E F m m m
    let x := greedy199Param G zero Y m k y
    let a := retained H T s f
    let j := greedyStepCount199 v a (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m k x j
    let B := greedyBasis (translateBlockBody U) G N m k x j
    let W := matMul R B L m r
    Γ ⊢[PRAAx] rankFraction S n t r v ⋏ translateCount S n t M j s v ⋏
      le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r ⋏
      columnCap J W L r α ⋏ le (clearCost ℓ W L r) (j*β) := by
  have hb := (numerical_bounds S n t srcF srcG large).andE₁
  have big : Γ ⊢[PRAAx] le (num 3) (base S n t) := by ipra_le! with [hb]
  have near := ProjectionData.near gs hs hp firstPlace ref
  have second := OrbitTests.bound gs gp hs hp hN iso action big near orbit
  exact tested_direct S n t M U p q D D' G H E F A T N m s v y w z f ℓ J R L α β Y C k
    srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
    firstPlace otherPlace ref second sub factor primeℓ caps cost

/-- Take the translated differences of the unnormalized map Z as the actual pool. -/
theorem tested_scaled (Z ρ : PTm 1)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat ρ Z m s) A m s)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    (caps : Γ ⊢[PRAAx] imageCaps (translateBlockBody U) J R L N m s
      (greedy199Param G zero (candidates (matMul E F m m m) Z T m s f) m s y) α)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) ℓ R L N m s
      (greedy199Param G zero (candidates (matMul E F m m m) Z T m s f) m s y) β) :
    let P := matMul E F m m m
    let Y := candidates P Z T m s f
    let x := greedy199Param G zero Y m s y
    let a := retained H T s f
    let j := greedyStepCount199 v a (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m s x j
    let B := greedyBasis (translateBlockBody U) G N m s x j
    let W := matMul R B L m r
    Γ ⊢[PRAAx] rankFraction S n t r v ⋏ translateCount S n t M j s v ⋏
      le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r ⋏
      columnCap J W L r α ⋏ le (clearCost ℓ W L r) (j*β) := by
  let P := matMul E F m m m
  let pool := candidates P Z T m s f
  let change := comparisonSection H T (scalarMat ρ s) s s (succ z) f
  have sub := projected_inside U (matMul Z (product T s f) m s s) s pr comm
  have factor := comparison_span P hs hp (Common.one_le_succ z) e per (scaled_columns T f eq)
  exact tested_from_orbit S n t M U p q D D' O G H E F A T N m s v y w z f ℓ J R L α β pool change s
    srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
    firstPlace otherPlace ref orbit sub factor primeℓ caps cost

open GaussianRationalRowIndependence (transpose)
open RationalFullRankSolver (fullColumns rightInverse)
open RationalMatrixAlgebra (integralRect)
open RationalCyclicAction (spanning_factor invariantFamily bound projected_product_cap measured_isometries)
open RationalIndependentColumns (inside_right_mul)
open RationalLocalClearing (localBudget_right_mul)
open RationalGaussianEmbedding (scalarZero)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)

/-- Rank, length and local cost of the same greedy selection from Y. -/
def selectionResult (S : Inputs) (n t M : PTm 1) (U : PTm 2)
    (G H E F T N m s v y f ℓ J R L α β Y k : PTm 1) :=
  let P := matMul E F m m m
  let x := greedy199Param G zero Y m k y
  let a := retained H T s f
  let j := greedyStepCount199 v a (baseLogNum S n t M) (baseLogDen S n t M)
  let r := greedyRank (translateBlockBody U) G N m k x j
  let B := greedyBasis (translateBlockBody U) G N m k x j
  let W := matMul R B L m r
  rankFraction S n t r v ⋏ translateCount S n t M j s v ⋏
    le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r ⋏
    columnCap J W L r α ⋏ le (clearCost ℓ W L r) (j*β)

/-- Once the actual pool satisfies the local budget, spanning and
the metric bound alone suffice for the selection argument. -/
theorem tested_pool (Z ρ V a u : PTm 1)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat ρ Z m s) A m s)
    (span : Γ ⊢[PRAAx] fullColumns (transpose V s k) k s)
    (cap : Γ ⊢[PRAAx] columnCap (metricGram G Z m s) V s k a)
    (inv : Γ ⊢[PRAAx] invariantFamily G Z T m s f)
    (sim : Γ ⊢[PRAAx] matEq (metricGram J R L m) (scaleMat u G m m) m m)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero u)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) ℓ R L N m k
      (greedy199Param G zero (matMul (candidates (matMul E F m m m) Z T m s f) V m s k) m k y) β) :
    Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L (multiply u (bound a f)) β
      (matMul (candidates (matMul E F m m m) Z T m s f) V m s k) k := by
  let P := matMul E F m m m
  let pool := matMul (candidates P Z T m s f) V m s k
  let change := matMul (rightInverse V s k)
    (comparisonSection H T (scalarMat ρ s) s s (succ z) f) k s s
  have sub := inside_right_mul V k (projected_inside U (matMul Z (product T s f) m s s) s pr comm)
  have factor := spanning_factor P hs hp (Common.one_le_succ z) e per eq span
  have caps := measured_isometries iso sim pos (projected_product_cap gs gp pr e inv cap)
  exact tested_from_orbit S n t M U p q D D' O G H E F A T N m s v y w z f ℓ J R L
    (multiply u (bound a f)) β pool change k srcF srcG large hM width hf level gs gp hs hp
    pr tr hN iso comm action e per trace firstPlace otherPlace ref orbit sub factor primeℓ caps cost

/-- Feed an arbitrary locally integral spanning list into the cyclic pool.
Charge for the differences before projection, then apply a single scale
for the measurement of all translates. The local budget is checked on
the map before inserting the list. -/
theorem tested_spanning (Z ρ V a u : PTm 1)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat ρ Z m s) A m s)
    (span : Γ ⊢[PRAAx] fullColumns (transpose V s k) k s)
    (cap : Γ ⊢[PRAAx] columnCap (metricGram G Z m s) V s k a)
    (inv : Γ ⊢[PRAAx] invariantFamily G Z T m s f)
    (sim : Γ ⊢[PRAAx] matEq (metricGram J R L m) (scaleMat u G m m) m m)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero u)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ) (int : Γ ⊢[PRAAx] integralRect ℓ V s k)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) ℓ R L N m s
      (greedy199Param G zero (candidates (matMul E F m m m) Z T m s f) m s y) β) :
    let P := matMul E F m m m
    let Y := matMul (candidates P Z T m s f) V m s k
    let x := greedy199Param G zero Y m k y
    let d := retained H T s f
    let j := greedyStepCount199 v d (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m k x j
    let B := greedyBasis (translateBlockBody U) G N m k x j
    let W := matMul R B L m r
    Γ ⊢[PRAAx] rankFraction S n t r v ⋏ translateCount S n t M j s v ⋏
      le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r ⋏
      columnCap J W L r (multiply u (bound a f)) ⋏ le (clearCost ℓ W L r) (j*β) := by
  exact tested_pool S n t M U p q D D' O G H E F A T N m s v y w z f ℓ J R L β k
    srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
    firstPlace otherPlace ref orbit Z ρ V a u eq span cap inv sim pos primeℓ
    (localBudget_right_mul primeℓ int cost)

open RationalFullRankSolver (leftInverse tested_pool_inputs)
open SpreadColumnBasis (sumWidth sumTest sumMetric sumBasis degreeRoom listInputs tested_classes)

/-- Select from all classes. The two input lists of small matrices determine
the same pool at every prime. The budget is measured in the local row bases
before the common short columns are inserted. -/
theorem tested_twisted (Z ρ u : PTm 1)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat ρ Z m s) A m s)
    (inv : Γ ⊢[PRAAx] invariantFamily G Z T m s f)
    (sim : Γ ⊢[PRAAx] matEq (metricGram J R L m) (scaleMat u G m m) m m)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero u)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    {shape rows c r h d boundY baseY degree B Y X C Q : PTm 1}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth shape rows c r)
    (room : Γ ⊢[PRAAx] degreeRoom shape rows c h d boundY baseY degree B)
    (inputs : Γ ⊢[PRAAx] listInputs ℓ shape rows c Y X C Q h d boundY r)
    (form : Γ ⊢[PRAAx] matEq (sumMetric shape rows c r) (metricGram G Z m s) s s) :
    let P := matMul E F m m m
    let pool := candidates P Z T m s f
    let test := sumTest ℓ shape rows c C Q h d r
    let V := sumBasis shape rows c Y X h d r
    (Γ ⊢[PRAAx] localBudget (translateBlockBody U) ℓ R L N m s
      (greedy199Param G zero (matMul pool (leftInverse test s s) m s s) m s y) β) →
    (Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L
      (multiply u (bound (natCode B) f)) β (matMul pool V m s s) s) := by
  intro P pool test V cost
  have all := tested_classes primeℓ dim room inputs
  have h := tested_pool_inputs primeℓ all form cost
  exact tested_pool S n t M U p q D D' O G H E F A T N m s v y w z f ℓ J R L β s
    srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
    firstPlace otherPlace ref orbit Z ρ V (natCode B) u eq h.andE₁ h.andE₂.andE₁ inv sim
    pos primeℓ h.andE₂.andE₂

open RationalCyclicAction (integralGauges localMap budget_before_translations)
open RationalLocalClearing (integralTranslates)
open SpreadColumnBasis (boxesByColour sourceBase sourceBound source_room)
open TerminalSourceFamilyTable (tableSize familyAt)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

/-- The explicit source constant pays for all columns. At a prime it
suffices to bound the original projected map in the local coordinates
if the generators and the translated measurements preserve integrality. -/
theorem tested_source (Z ρ u : PTm 1)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat ρ Z m s) A m s)
    (inv : Γ ⊢[PRAAx] invariantFamily G Z T m s f)
    (sim : Γ ⊢[PRAAx] matEq (metricGram J R L m) (scaleMat u G m m) m m)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero u)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    {shape rows c r k₀ h a Y X C Q y' : PTm 1} {U' : PTm 2}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth shape rows c r)
    (cell : Γ ⊢[PRAAx] lt c (tableSize shape))
    (occupied : Γ ⊢[PRAAx] le one (length (familyAt shape rows c)))
    (hk : Γ ⊢[PRAAx] le one k₀) (places : Γ ⊢[PRAAx] le one f) (hh : Γ ⊢[PRAAx] le one h)
    (rowCount : Γ ⊢[PRAAx] le rows (f*k₀)) (boxes : Γ ⊢[PRAAx] boxesByColour shape c f a)
    (inputs : Γ ⊢[PRAAx] listInputs ℓ shape rows c Y X C Q k₀ f (sourceBase k₀ f h) r)
    (form : Γ ⊢[PRAAx] matEq (sumMetric shape rows c r) (metricGram G Z m s) s s)
    (translate : Γ ⊢[PRAAx] integralTranslates U U' ℓ R L m N y y') :
    let P := matMul E F m m m
    let test := sumTest ℓ shape rows c C Q k₀ f r
    let V := sumBasis shape rows c Y X k₀ f r
    let pool := matMul (candidates P Z T m s f) V m s s
    let price := bound (natCode (sourceBound k₀ f h a)) f
    (Γ ⊢[PRAAx] integralGauges ℓ test T s f) →
    (Γ ⊢[PRAAx] le (clearCost ℓ (matMul R (localMap P Z test m s) L m s) L s) β) →
    (Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L
      (multiply u price) β pool s) := by
  intro P test V pool price gauged cost
  have room := source_room cell occupied hk places hh rowCount boxes
  have all := tested_classes primeℓ dim room inputs
  exact tested_twisted S n t M U p q D D' O G H E F A T N m s v y w z f ℓ J R L β
    srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
    firstPlace otherPlace ref orbit Z ρ u eq inv sim pos primeℓ dim room inputs form
    (budget_before_translations primeℓ all.andE₂.andE₁ gauged translate cost)

open SpreadColumnBasis (Measurement validActions classActions actionCycles action_laws supportedFamily permutations_of_code
  permutation_invariant permutation_gauges ranks_of_inputs)
open RationalIndependentColumns (measuredMetric measured_scaled)

omit iso e per trace in
/-- The same class moves control the lengths and all local translates.
Cyclic labels, local squares and returns supply the rank estimate.
One projected cost remains per prime. The chosen metric on the measured
space agrees with the scaled target metric on the image. -/
theorem tested_actions (Z ρ u : PTm 1) (target : Measurement 1)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat ρ Z m s) A m s)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero u)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    {shape rows c r k₀ h a Y X C Q tags K coordinates : PTm 1}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth shape rows c r)
    (cell : Γ ⊢[PRAAx] lt c (tableSize shape))
    (occupied : Γ ⊢[PRAAx] le one (length (familyAt shape rows c)))
    (hk : Γ ⊢[PRAAx] le one k₀) (places : Γ ⊢[PRAAx] le one f) (hh : Γ ⊢[PRAAx] le one h)
    (rowCount : Γ ⊢[PRAAx] le rows (f*k₀)) (boxes : Γ ⊢[PRAAx] boxesByColour shape c f a)
    (inputs : Γ ⊢[PRAAx] listInputs ℓ shape rows c Y X C Q k₀ f (sourceBase k₀ f h) r)
    (form : Γ ⊢[PRAAx] matEq (sumMetric shape rows c r) (metricGram G Z m s) s s)
    (valid : Γ ⊢[PRAAx] validActions shape rows c k₀ f r tags K f)
    (code : Γ ⊢[PRAAx] T ≐ classActions shape rows c k₀ f r tags K f)
    (cycles : Γ ⊢[PRAAx] actionCycles shape rows c k₀ f r tags K f coordinates z)
    (checks : Γ ⊢[PRAAx] supportedFamily ℓ shape rows c C Q k₀ f r tags K f)
    (read : Γ ⊢[PRAAx] target.checks U ℓ R L m N y)
    (metric : Γ ⊢[PRAAx] matEq
      (sumMetric target.shape target.rows target.cell target.classes) G m m) :
    let P := matMul E F m m m
    let test := sumTest ℓ shape rows c C Q k₀ f r
    let V := sumBasis shape rows c Y X k₀ f r
    let pool := matMul (candidates P Z T m s f) V m s s
    let price := bound (natCode (sourceBound k₀ f h a)) f
    let J := measuredMetric (scaleMat u G m m) R L m
    (Γ ⊢[PRAAx] le (clearCost ℓ (matMul R (localMap P Z test m s) L m s) L s) β) →
    (Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L
      (multiply u price) β pool s) := by
  intro P test V pool price J cost
  have laws := action_laws dim valid code cycles
  ipra_rcases laws as ⟨e,per,trace⟩
  have g := permutations_of_code valid code
  have inv := permutation_invariant cell occupied dim g form
  have gauged := permutation_gauges cell occupied dim g primeℓ (ranks_of_inputs inputs) checks
  have iso := target.measured_isometries read metric
  have hR := target.measured_translates primeℓ read
  exact tested_source S n t M U p q D D' O G H E F A T N m s v y w z f ℓ J R L β
    srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
    firstPlace otherPlace ref orbit Z ρ u eq inv (measured_scaled u G hR.andE₁) pos primeℓ dim
    cell occupied hk places hh rowCount boxes inputs form hR.andE₂ gauged cost

open SpreadColumnBasis (scalarMoves scalarTest scalarBasis scalar_laws scalar_gauges repeated_inputs)
open RationalCyclicAction (weightedProjection ramifiedScale pricedRestriction onRamified)

section ScalarResidues

variable (Z ρ u : PTm 1) (target : Measurement 1)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat ρ Z m s) A m s)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero u)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    {shape rows c B k₀ h a Y₀ X C₀ Q : PTm 1}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth shape rows c (pw (succ z) f * B))
    (cell : Γ ⊢[PRAAx] lt c (tableSize shape))
    (occupied : Γ ⊢[PRAAx] le one (length (familyAt shape rows c)))
    (hk : Γ ⊢[PRAAx] le one k₀) (places : Γ ⊢[PRAAx] le one f) (hh : Γ ⊢[PRAAx] le one h)
    (rowCount : Γ ⊢[PRAAx] le rows (f*k₀)) (boxes : Γ ⊢[PRAAx] boxesByColour shape c f a)
    (inputs : Γ ⊢[PRAAx] listInputs ℓ shape rows c Y₀ X C₀ Q k₀ f (sourceBase k₀ f h) B)
    (form : Γ ⊢[PRAAx] matEq (sumMetric shape rows c (pw (succ z) f * B)) (metricGram G Z m s) s s)
    (read : Γ ⊢[PRAAx] target.checks U ℓ R L m N y)
    (metric : Γ ⊢[PRAAx] matEq
      (sumMetric target.shape target.rows target.cell target.classes) G m m)
    {weights factor V : PTm 1}
    (proj : Γ ⊢[PRAAx] weightedProjection U ℓ (matMul E F m m m) weights factor m N y)

include eq pos primeℓ dim cell occupied hk places hh rowCount boxes inputs form read metric proj

omit iso e per trace in
/-- Selection with one box of scalar residues per enlarged-level class.
All generator matrices, the short basis and the local tests are computed.
The lift need only be integral on the restricted ramified subspace. -/
theorem tested_residues {K : PTm 1}
    (price : Γ ⊢[PRAAx] pricedRestriction ℓ K s β) :
    let T := scalarMoves shape rows c z f B
    let test := scalarTest ℓ shape rows c C₀ Q k₀ f z B
    let basis := scalarBasis shape rows c Y₀ X k₀ f z B
    let pool := matMul (candidates (matMul E F m m m) Z T m s f) basis m s s
    let J := measuredMetric (scaleMat u G m m) R L m
    (Γ ⊢[PRAAx] ramifiedScale Z T factor V m s f) →
    (Γ ⊢[PRAAx] onRamified ℓ (target.frame ℓ) V test K T m s (succ z) f) →
    (Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L
      (multiply u (bound (natCode (sourceBound k₀ f h a)) f)) β pool s) := by
  intro T test basis pool J scale lift
  have laws := scalar_laws dim (Prf.eqRefl T) form
  ipra_rcases laws as ⟨e,per,trace,inv⟩
  have source := scalar_gauges primeℓ cell occupied dim (Prf.eqRefl T) inputs
  have cost := target.measured_budget (G := G) primeℓ read source.andE₁ source.andE₂ e per
    proj scale price lift
  have iso := target.measured_isometries read metric
  have room := source_room cell occupied hk places hh rowCount boxes
  have repeated := repeated_inputs (pw_one_le (Common.one_le_succ z) f) inputs
  exact tested_twisted S n t M U p q D D' O G H E F A T N m s v y w z f ℓ J R L β
    srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
    firstPlace otherPlace ref orbit Z ρ u eq inv (measured_scaled u G cost.andE₁) pos primeℓ dim
    room repeated form cost.andE₂

open SpreadRamifiedIndex (Index LevelMap Augmentation allowance index_restriction)

omit iso e per trace in
/-- Pay exactly the exponent of the source index program as the allowance
per translate. The level is one more than the period of the rotations. -/
theorem tested_index (cutoff disc modulus steps height : PTm 1)
    (levelData : LevelMap 1) (aug : Augmentation 1) :
    let I : Index 1 := ⟨succ (succ z),cutoff,disc,modulus,steps,height,base S n t⟩
    let β := allowance I ℓ f s
    let T := scalarMoves shape rows c z f B
    let test := scalarTest ℓ shape rows c C₀ Q k₀ f z B
    let basis := scalarBasis shape rows c Y₀ X k₀ f z B
    let pool := matMul (candidates (matMul E F m m m) Z T m s f) basis m s s
    let J := measuredMetric (scaleMat u G m m) R L m
    (Γ ⊢[PRAAx] ramifiedScale Z T factor V m s f) →
    (Γ ⊢[PRAAx] SpreadRamifiedIndex.checks I levelData aug ℓ (target.frame ℓ) V test T m s (succ z) f) →
    (Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L
      (multiply u (bound (natCode (sourceBound k₀ f h a)) f)) β pool s) := by
  intro I β T test basis pool J scale localChecks
  have data := index_restriction I levelData aug primeℓ localChecks
  exact tested_residues S n t M U p q D D' O G H E F A N m s v y w z f ℓ R L β
    srcF srcG large hM width hf level gs gp hs hp pr tr hN comm action firstPlace otherPlace
    ref orbit Z ρ u target eq pos primeℓ dim cell occupied hk places hh rowCount boxes inputs
    form read metric proj data.andE₁ scale data.andE₂

end ScalarResidues

#print axioms tested_index
#print axioms tested_residues
#print axioms tested_actions
#print axioms tested_source
#print axioms tested_twisted
#print axioms tested_pool
#print axioms tested_spanning
#print axioms tested_from_orbit
#print axioms tested_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
