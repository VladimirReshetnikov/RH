import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyIndependent

/-! # From the cyclic source to the ordinary translate count

Choose original projected pivots, then translate those pivots and
absorb independent columns in the target. The bill at the second
stage uses the full source dimension r. -/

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
open RationalIndependentColumns (columnCap selectedRank selectedBlock projected_pool_rank select_prefix)
open RationalLocalClearing (clearCost)
open RationalCyclicAction (retained retained_rank commuting periodic traceBound integralFamily
  invariantFamily bound selected_test)
open Primes (prime)


open TerminalJoinNearBound (baseLogNum baseLogDen translateCount)
open RationalIndependentColumns (inside isometries secondMoment)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RootFreeGreedyRank (greedyStepCount199)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M z f : PTm 1)

def width (G T P A L m f : PTm 1) := selectedRank G (pool T P A L m f) L m

def block (G T P A L m f : PTm 1) :=
  selectedBlock G (pool T P A L m f) L m (width G T P A L m f)

theorem cyclic_selection (U : PTm 2) (G T P A L m r D N v y : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (hf : Γ ⊢[PRAAx] le f (base S n t))
    (level : Γ ⊢[PRAAx] le (pw (base S n t) (num 9)) (succ z))
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (pr : Γ ⊢[PRAAx] orthProjector G P L)
    (tr : Γ ⊢[PRAAx] matTrace P L ≐ natCode r)
    (inj : Γ ⊢[PRAAx] positivePivots (metricGram G A L m) m)
    (e : Γ ⊢[PRAAx] commuting T m f) (per : Γ ⊢[PRAAx] periodic T m (succ z) f)
    (trace : Γ ⊢[PRAAx] traceBound T m (succ z) f m)
    (room : let K := rankFactor (farCutoff S n t) (base S n t)
      Γ ⊢[PRAAx] le (two*(K+one)*L+m) (two*(K+one)*m+two*r))
    (hM : Γ ⊢[PRAAx] le one M) (hr : Γ ⊢[PRAAx] le one r)
    (target : Γ ⊢[PRAAx] orthProjector G D L)
    (dim : Γ ⊢[PRAAx] matTrace D L ≐ natCode v)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N L y)
    (sub : Γ ⊢[PRAAx] inside U D (block G T P A L m f) N L (width G T P A L m f) y)
    (moment : Γ ⊢[PRAAx] secondMoment U G (block G T P A L m f)
      N L (width G T P A L m f) v (base S n t) y) :
    let V := block G T P A L m f
    let s := width G T P A L m f
    let p := greedy199Param G (metricGram G V L s) V L s y
    let j := greedyStepCount199 v s (baseLogNum S n t M) (baseLogDen S n t M)
    let q := greedyRank (translateBlockBody U) G N L s p j
    let W := greedyBasis (translateBlockBody U) G N L s p j
    Γ ⊢[PRAAx] rankFraction S n t q v ⋏ translateCount S n t M j r v ⋏
      le one q ⋏ le q v ⋏ positivePivots (metricGram G W L q) q ⋏ matEq (matMul D W L L q) W L q := by
  intro V s p j q W
  have rank := cyclic_rank S n t z f G T P A L m r srcF srcG large hf level sym piv pr tr inj e per trace room
  have pos := (select_prefix G (pool T P A L m f) L m s sym piv (le_refl s)).andE₁
  exact select_independent S n t M U G D V N L s r v y srcF srcG large hM sym piv target dim
    pos hr rank hN iso sub moment

#print axioms cyclic_selection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
