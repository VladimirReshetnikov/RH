import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnVanishingMotion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLiftAnnihilation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelIdealTest

/-! # Radical tests on the regular character of the ordinary marked seeds

Both tests act on the matrix used by the local lift. For a fixed
proper width each test sums over the radical independently at every
slot of one level prime. The remaining prime acts by the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open ModularArithmetic.ColumnFrames.PrimaryFamily (canonical_stable_part radicalMatrixSum)
open OrdinaryInvolutionQueryRule (Request)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matEq matMul)
open RationalProjectedEnergy.Regular (ideal tensorTest liftLeftTest liftRightTest stable_tensorSeeds
  annihilate_ideal_liftLeft annihilate_ideal_liftRight)
open RationalTensorPower (stable_id)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w : RegularWitness) {b : PTm 1}

theorem query_marked_ideals (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b (querySpan q w.projection.span).d) :
    let e := querySpan q w.projection.span
    let N := e.N
    let v := (markedSeeds q w).extend e
    let t := fun p => tensorTest p e.d e.f (radicalMatrixSum p e.d b)
    let S := liftLeftTest e.q e.p e.d e.f (t e.q)
    let T := liftRightTest e.q e.p e.d e.f (t e.p)
    Γ ⊢[PRAAx] matEq (matMul S (ideal v.W N v.j e.args) N N N) (zeroMat N N) N N ⋏
      matEq (matMul T (ideal v.Y N v.k e.args) N N N) (zeroMat N N) N N := by
  intro e N v t S T
  have h := query_span_fields q w.projection.span guard
  have hq := h.andE₁.andE₁
  have hp := h.andE₂.andE₁
  have a := query_marked_cancellation q w guard hl hb
  have l := stable_tensorSeeds e.f hq (stable_id hq e.d one) (canonical_stable_part h.andE₁)
  have r := stable_tensorSeeds e.f hp (stable_id hp e.d one) (canonical_stable_part h.andE₂)
  exact .andI (annihilate_ideal_liftLeft (S := t e.q) hq hp (Tuple.permutes_power e.d e.f hq) l a.andE₁)
    (annihilate_ideal_liftRight (S := t e.p) hq hp (Tuple.permutes_power e.d e.f hp) r a.andE₂)

theorem query_marked_product (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b (querySpan q w.projection.span).d) :
    let e := querySpan q w.projection.span
    let N := e.N
    let v := (markedSeeds q w).extend e
    let a := (projected q (withSeeds q w v)).projection
    let P := a.first.regularProduct a.second N e.args
    let t := fun p => tensorTest p e.d e.f (radicalMatrixSum p e.d b)
    let S := liftLeftTest e.q e.p e.d e.f (t e.q)
    let T := liftRightTest e.q e.p e.d e.f (t e.p)
    Γ ⊢[PRAAx] idempotent P (one*N) ⋏ matEq (matMul S P N N N) (zeroMat N N) N N ⋏
      matEq (matMul T P N N N) (zeroMat N N) N N := by
  intro e N v a P t S T
  have h := query_span_fields q w.projection.span guard
  have hq := h.andE₁.andE₁
  have hp := h.andE₂.andE₁
  have z := query_marked_ideals q w guard hl hb
  let D := w.projection.first
  let J := w.projection.second
  exact .andI (D.fromSeeds_product_idempotent J v.W v.j v.Y v.k e.d e.f hq hp)
    (D.fromSeeds_product_tests J (d := e.d) (f := e.f) hq hp z.andE₁ z.andE₂)

#print axioms query_marked_ideals
#print axioms query_marked_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
