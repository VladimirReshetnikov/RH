import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyPoolTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiscardedProduct

/-! # One tested greedy basis from the two place estimates

Charge each discarded component on the original source. The selected
basis depends on the two projectors and the action, but is independent
of the test, prime and local reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (rankFraction base farCutoff)
open TerminalLongFormBudget (rankFactor)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric matTrace)
open RationalMetricTraceInequalities (orthProjector)
open RationalSymmetricFactorization (symmetric positivePivots)
open TerminalJoinNearBound (baseLogNum baseLogDen translateCount)
open RationalIndependentColumns (original_budget original_width isometries)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RootFreeGreedyRank (greedyStepCount199)
open RationalDivision (rationalEq_of_eq)
open GammaEulerMesh (factorial_positive)
open SpreadWeightLogNear (far_cutoff_guards near_log_enough)
open SpreadWeightLogLevel (weight_base_size)
open GeometricSequenceDecay (one_le_rank)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1)

open RationalCyclicAction (sourceProjection candidates retained traceBound commuting periodic product
  retained_fraction cyclic_pool_selection projection_rank)
open RationalProjectedEnergy (gramOp nearIdentity projected_rate retainedEnergy singleBound
  leftAction preserves)

open Primes (prime)
open RationalProjectedEnergy (discardedBound retained_two)
open RationalCyclicAction (reducedTests greedy_pool_tests bound integralFamily)
open RationalLocalClearing (clearCost)
open RationalIndependentColumns (columnCap)

theorem tested_two_places (U p q Z : PTm 2)
    (G H E F A T N m s v y w z f ℓ J R L α β u : PTm 1)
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
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s (base S n t))
    (left : Γ ⊢[PRAAx] orthProjector G E m)
    (badE : Γ ⊢[PRAAx] discardedBound G H E A m s (pw (base S n t) (num 4)) (two*s))
    (badF : Γ ⊢[PRAAx] discardedBound G H F A m s (pw (base S n t) (num 4)) (two*s))
    (second : Γ ⊢[PRAAx] singleBound U G H A N m s v (base S n t) y)
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    (js : Γ ⊢[PRAAx] symmetric J L) (jp : Γ ⊢[PRAAx] positivePivots J L)
    (int : Γ ⊢[PRAAx] integralFamily ℓ T s f)
    (tests : Γ ⊢[PRAAx] reducedTests U Z ℓ J R (candidates (matMul E F m m m) A T m s f)
      T L N m s f α β y u) :
    let P := matMul E F m m m
    let Y := candidates P A T m s f
    let x := greedy199Param G zero Y m s y
    let a := retained H T s f
    let j := greedyStepCount199 v a (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m s x j
    let B := greedyBasis (translateBlockBody U) G N m s x j
    let W := matMul R B L m r
    Γ ⊢[PRAAx] rankFraction S n t r v ⋏ translateCount S n t M j s v ⋏
      le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r ⋏
      columnCap J W L r (bound α f) ⋏ le (clearCost ℓ W L r) (j*β) := by
  intro P Y x a j r B W
  have hb := le_trans Common.one_le_two (at_base S n t srcF srcG large)
  have h := projection_rank H T s f hs hp
  have first := retained_two gs gp hs hp left pr h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hb near badE badF
  have sel := cyclic_moments S n t M U p q G H P A T N m s v y w z f srcF srcG large hM width
    hf level gs gp hs hp pr tr hN iso comm action e per trace near first second
  dsimp only at sel
  ipra_rcases sel as ⟨frac,cost,nz,dim,pos,fix⟩
  have test := greedy_pool_tests U Z ℓ G J R Y T L N m s f α β y u j primeℓ gs gp js jp e int hN tests
  exact .andI frac (.andI cost (.andI nz (.andI dim (.andI pos (.andI fix test)))))

#print axioms tested_two_places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
