import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicTwoPlaces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyPoolDirect

/-! # Select the ordinary basis directly from the ramified pool

The comparison map and the pool need not have the same normalization
or width. Only the pool is subject to the size and local tests. -/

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
open RationalProjectedEnergy (ProjectionData)
open RationalLocalClearing (clearCost localBudget greedy_cost)
open RationalIndependentColumns (columnCap imageCaps inside pool_rank greedy_cap)
open RationalProjectedEnergy (retained_two)

/-- The four numerical conclusions used by the determinant argument. -/
def selectionRanks (S : Inputs) (n t M r v j s : PTm 1) :=
  rankFraction S n t r v ⋏ translateCount S n t M j s v ⋏ le one r ⋏ le r v

variable (U p q : PTm 2) (D D' : ProjectionData 1)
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
    (second : Γ ⊢[PRAAx] singleBound U G H A N m s v (base S n t) y)
    (sub : Γ ⊢[PRAAx] inside U (matMul E F m m m) Y N m k y)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s)
      (matMul (matMul E F m m m) (matMul A (sourceProjection H T s f) m s s) m m s) m s)

include srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
  firstPlace otherPlace ref second sub factor

theorem ranked_direct :
    let P := matMul E F m m m
    let x := greedy199Param G zero Y m k y
    let a := retained H T s f
    let j := greedyStepCount199 v a (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m k x j
    let B := greedyBasis (translateBlockBody U) G N m k x j
    Γ ⊢[PRAAx] rankFraction S n t r v ⋏ translateCount S n t M j s v ⋏
      le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r := by
  intro P x a j r B
  let b := base S n t
  let K := rankFactor (farCutoff S n t) b
  let l := baseLogNum S n t M
  let d := baseLogDen S n t M
  ipra_rcases numerical_bounds S n t srcF srcG large as ⟨hb,hk,size⟩
  have hd : Γ ⊢[PRAAx] le one d := factorial_positive _
  have hi : Γ ⊢[PRAAx] le one (succ z) := by ipra_pos
  have pos : Γ ⊢[PRAAx] le one b := by ipra_le! with [hb]
  have wide : Γ ⊢[PRAAx] le (pw b (num 8)*f) (succ z) :=
    le_trans (le_congr (.eqRefl _) (pw_succ b (num 8)).eqSymm (mul_le_mul_left _ hf)) level
  have loss := retained_fraction H T s (succ z) f _ hs hp hi e per trace (pw_one_le pos _) wide
  have h := projection_rank H T s f hs hp
  have near := ProjectionData.near gs hs hp firstPlace ref
  have left := ProjectionData.loss gs gp hs hp pos firstPlace
  have right := ProjectionData.loss gs gp hs hp pos otherPlace
  have first := retained_two gs gp hs hp left.andE₁ pr h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ pos near
    left.andE₂ right.andE₂
  exact pool_rank U p q G H P (sourceProjection H T s f) A Y C N m s k v a b K y w l d
    gs gp hs hp pr h.andE₁ tr hN iso comm action hb width h.andE₂.andE₂ loss hk size hd
    (near_log_enough S n t M srcF srcG large hM) near first second sub factor

theorem tested_direct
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
  intro P x a j r B W
  have sel := ranked_direct S n t M U p q D D' G H E F A T N m s v y w z f Y C k
    srcF srcG large hM width hf level gs gp hs hp pr tr hN iso comm action e per trace
    firstPlace otherPlace ref second sub factor
  have cap := greedy_cap _ _ _ _ _ _ _ _ _ _ j gs gp hN caps
  have localCost := greedy_cost _ _ _ _ _ _ _ _ _ _ j primeℓ gs gp hN cost
  ipra_rcases sel as ⟨reach,count,pos,dim,piv,fix⟩
  exact .andI reach (.andI count (.andI pos
    (.andI dim (.andI piv (.andI fix (.andI cap.andE₂ localCost.andE₂))))))

#print axioms ranked_direct
#print axioms tested_direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
