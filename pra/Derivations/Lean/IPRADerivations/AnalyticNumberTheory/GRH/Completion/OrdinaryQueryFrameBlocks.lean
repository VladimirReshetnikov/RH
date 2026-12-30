import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramePrime
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCongruence

/-! # Ordinary frame test from congruent blocks of the generating kernel -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalIndependentColumns (selectedRank)
open RationalMatrixAlgebra (integralRect identityMat)
open RationalProjectedEnergy.Regular (blockConstant block_cost)
open SpreadRamifiedIndex (RegularWitness)

variable {D : PRAModel} {t : D.V} (q : Request) (w : RegularWitness) (r v e M Y y p j T : PTm 1)

theorem framePrime_of_blocks
    (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (hp : prime p ∈ theory D t)
    (iw : let u := (markedProjection q w).span
          integralRect p u.table u.rows u.cols ∈ theory D t)
    (h : let u := (markedProjection q w).span
         blockConstant u.K p j u.z T u.m u.k u.N ∈ theory D t)
    (bound : let a := markedProjection q w
             let u := a.span
             let c := selectedRank (identityMat u.m) T u.m u.k * j
             zle (requiredOrder q r v e M p + ZT.ofNat (two*c))
               (frameAllowance q w v e Y y p + ZT.ofNat (two*a.columns*j)) ∈ theory D t) :
    framePrime q w r v e M Y y p (theory D t) := by
  let u := (markedProjection q w).span
  refine ⟨j,selectedRank (identityMat u.m) T u.m u.k * j,?_,bound⟩
  ipra_derive [guard,hp,iw,h]
  have fields := query_span_fields q w.projection.span guard
  exact block_cost (K := u.K) (q := u.q) (p := u.p) (d := u.d) (f := u.f)
    (z := u.z) (m := u.m) (k := u.k) (T := T) (e := j) (ℓ := p)
    fields.andE₁.andE₁ fields.andE₂.andE₁ hp h iw

#print axioms framePrime_of_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
