import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryAnnihilation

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
open ModularArithmetic.ColumnFrames.PrimaryFamily (primary_ideal_tests radicalMatrixSum)
open OrdinaryInvolutionQueryRule (Request)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matEq matMul)
open RationalProjectedEnergy.Regular (ideal tensorTest liftLeftTest liftRightTest)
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
  have h := query_span_fields q w.projection.span guard
  have d := (query_span_dimension_prime q w.projection.span guard).andE₁
  exact primary_ideal_tests (querySpan q w.projection.span).f
    h.andE₁.andE₂.andE₂ h.andE₂.andE₂.andE₂ d hl hb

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
