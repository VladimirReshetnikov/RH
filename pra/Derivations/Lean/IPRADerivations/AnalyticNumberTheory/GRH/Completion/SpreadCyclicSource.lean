import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedPoolRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicSelectedTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedSource

/-! # Projected cyclic source at the ordinary rank threshold

The dimensions can now be read from the action. The estimate
requires individual orbit trace bounds but no free action of
the product group. Select the columns before choosing a prime. -/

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

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t z f : PTm 1)

def pool (T P A L m f : PTm 1) :=
  matMul (matMul P A L L m) (RationalCyclicAction.product T m f) L m m

theorem cyclic_rank (G T P A L m r : PTm 1)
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
      Γ ⊢[PRAAx] le (two*(K+one)*L+m) (two*(K+one)*m+two*r)) :
    Γ ⊢[PRAAx] rankFraction S n t (selectedRank G (pool T P A L m f) L m) r := by
  let K := rankFactor (farCutoff S n t) (base S n t)
  let J := metricGram G A L m
  let s := retained J T m f
  have width := source_width S n t z f srcF srcG large hf level
  have dim := retained_rank J T m (succ z) f m (metricGram_symmetric G A L m sym) inj
    (Common.one_le_succ z) e per trace
  have loss := SpreadRamifiedDimension.loss (two*(K+one)) m s f (succ z)
    (Common.one_le_succ z) width.andE₂ dim
  exact SpreadRamifiedDimension.projected_fraction K m s L r _ loss room
    (projected_pool_rank G P A _ L m m r sym piv pr tr inj)

theorem cyclic_block (G T P A L m r p H F U N a : PTm 1)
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
    (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralFamily p T m f)
    (hsym : Γ ⊢[PRAAx] symmetric H N) (hpiv : Γ ⊢[PRAAx] positivePivots H N)
    (iso : Γ ⊢[PRAAx] invariantFamily H U T N m f)
    (cap : Γ ⊢[PRAAx] columnCap H U N m a)
    (eq : Γ ⊢[PRAAx] matEq (matMul U (RationalCyclicAction.product T m f) N m m)
      (matMul F (pool T P A L m f) N L m) N m) :
    let Y := pool T P A L m f
    let s := selectedRank G Y L m
    let V := selectedBlock G Y L m s
    let W := matMul F V N L s
    Γ ⊢[PRAAx] rankFraction S n t s r ⋏ positivePivots (metricGram G V L s) s ⋏
      columnCap H W N s (bound a f) ⋏ le (clearCost p W N s) (clearCost p U N m) := by
  intro Y s V W
  have size := cyclic_rank S n t z f G T P A L m r srcF srcG large hf level sym piv pr tr inj e per trace room
  exact .andI size (.andI (select_prefix G Y L m s sym piv (le_refl s)).andE₁
    (selected_test p G H F Y U T L N m f a s hp sym piv hsym hpiv e int iso cap eq (le_refl s)))

#print axioms cyclic_rank
#print axioms cyclic_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
