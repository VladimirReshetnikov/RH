import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPoolSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyIndependent

/-! # Cyclic difference selection at the ordinary RH parameters

The three energy estimates use the original metric and one group sum.
The dimension rate is a consequence of the first two estimates.
The output charges every original source column on each translate. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

theorem cyclic_moments (U p q : PTm 2) (G H P A T N m s v y w z f : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hM : Γ ⊢[PRAAx] le one M) (width : Γ ⊢[PRAAx] le one s)
    (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z))
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (comm : Γ ⊢[PRAAx] preserves U P N m y)
    (action : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (e : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s (succ z) f)
    (trace : Γ ⊢[PRAAx] traceBound T s (succ z) f s)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s (base S n t))
    (first : let Q := sourceProjection H T s f
      Γ ⊢[PRAAx] retainedEnergy G H (matMul P (matMul A Q m s s) m m s) m s (retained H T s f) (base S n t))
    (second : Γ ⊢[PRAAx] singleBound U G H A N m s v (base S n t) y) :
    let Y := candidates P A T m s f
    let x := greedy199Param G zero Y m s y
    let a := retained H T s f
    let j := greedyStepCount199 v a (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m s x j
    let B := greedyBasis (translateBlockBody U) G N m s x j
    Γ ⊢[PRAAx] rankFraction S n t r v ⋏ translateCount S n t M j s v ⋏
      le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r := by
  intro Y x a j r B
  let b := base S n t
  let K := rankFactor (farCutoff S n t) b
  let l := baseLogNum S n t M
  let d := baseLogDen S n t M
  ipra_rcases numerical_bounds S n t srcF srcG large as ⟨hb,hk,size⟩
  have hd : Γ ⊢[PRAAx] le one d := factorial_positive _
  have hi : Γ ⊢[PRAAx] le one (succ z) := by ipra_pos
  have fit := (source_width S n t z f srcF srcG large hf level).andE₂
  have room' : Γ ⊢[PRAAx] le ((K+one)*f) (succ z) :=
    le_trans (mul_le_mul_right f (le_congr (.eqRefl _) (by ipra_ring)
      (le_add_left (K+one) (K+one)))) fit
  have rank := retained_fraction H T s (succ z) f (K+one) hs hp hi e per trace (le_add_left one K) room'
  have frac := le_congr (congrMul (add_monus K one) (.eqRefl s)) (.eqRefl _) rank
  have bill := original_budget K s a v l d hk width hd frac
  have rate := projected_rate gs gp hs hp pr (projection_rank H T s f hs hp).andE₁ tr hb
    (original_width K s a hk frac) near first
  have hv : Γ ⊢[PRAAx] le one v := one_le_rank _ _ _ _ (by ipra_le!) bill.andE₁ rate
  have wide : Γ ⊢[PRAAx] le (pw b (num 8)*f) (succ z) :=
    le_trans (le_congr (.eqRefl _) (pw_succ b (num 8)).eqSymm (mul_le_mul_left _ hf)) level
  have sel := cyclic_pool_selection U p q G H P A T N m s v b (K+one) y w (succ z) f l d
    gs gp hs hp pr tr hN iso comm action e per trace hi wide hb hv bill.andE₁ (le_add_left one K)
    size hd rate (near_log_enough S n t M srcF srcG large hM) near first second
  have done := le_congr (congrMul (add_monus K one) (.eqRefl v)) (.eqRefl _) sel.andE₁
  exact .andI done (.andI bill.andE₂ (.andI (one_le_rank _ _ _ _ hk hv done) sel.andE₂.andE₂))

#print axioms cyclic_moments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
