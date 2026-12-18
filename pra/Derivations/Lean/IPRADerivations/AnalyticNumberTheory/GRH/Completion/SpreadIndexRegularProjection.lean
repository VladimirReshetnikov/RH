import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMatrixData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularFrame

/-! # Projection and prime tests on a regular span

Read the target dimension from the span and the trace width from
the projected rank. A single copy of the full regular representation
supplies the character, while the selected span supplies the action
for the orbit and for the local tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (permutation)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalIndependentColumns (selectedRank)
open RationalLocalInversion (scaleMat)
open RationalNaturalScaling (nat_nonzero)
open RationalProjectedEnergy (gramOp nearIdentity ProjectionData OrbitTests singleBound)
open RationalProjectedEnergy.Regular (Span central_laws)
open RationalSymmetricFactorization (symmetric positivePivots)
open TerminalJoinNearBound (base)

structure RegularProjection where
  span : Span 1
  first : ProjectionData 1
  second : ProjectionData 1
  H : PTm 1
  E : PTm 1
  F : PTm 1
  Z : PTm 1
  scale : PTm 1
  width : PTm 1

namespace RegularProjection

variable {Γ : List (Fm PTm 1)} (a : RegularProjection) (S : Inputs) (t : PTm 1)

def maps : OrbitMatrices :=
  let e := a.span
  ⟨Span.actions, permutation false, permutation true, a.first, a.second, e.metric,
    a.H, a.E, a.F, a.Z, a.scale, e.N, e.target, a.width, e.actionCode, e.args, e.basis, e.rows⟩

def columns := selectedRank a.span.metric a.maps.projector a.span.target a.span.target
def normalized := scaleMat a.scale a.Z a.span.target a.width

def moments :=
  let e := a.span
  let b := base S cutoffCoordinate t
  symmetric a.H a.width ⋏ positivePivots a.H a.width ⋏
    a.first.regularTest e.N e.args ⋏ a.second.regularTest e.N e.args ⋏
    a.first.estimates Span.actions e.metric a.H a.E a.normalized e.target a.width b e.N e.actionCode ⋏
    a.second.estimates Span.actions e.metric a.H a.F a.normalized e.target a.width b e.N e.actionCode ⋏
    nearIdentity (gramOp e.metric a.H a.normalized e.target a.width) a.width b

def diagonal :=
  let e := a.span
  singleBound Span.actions e.metric a.H a.normalized e.N e.target
    a.width a.columns (base S cutoffCoordinate t) e.actionCode

/-- Use the finite rank and approximation tests when they are available.
The direct orbit bound also admits realified complex estimates. -/
theorem diagonal_of_check (O : OrbitTests 1)
    (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (big : Γ ⊢[PRAAx] le (num 3) (base S cutoffCoordinate t))
    (pair : Γ ⊢[PRAAx] a.moments S t) :
    let e := a.span
    (Γ ⊢[PRAAx] O.check Span.actions (permutation true) e.metric a.H a.normalized e.N e.target
      a.width a.columns (base S cutoffCoordinate t) e.actionCode e.args) →
    (Γ ⊢[PRAAx] a.diagonal S t) := by
  intro e h
  ipra_rcases a.span.laws hq hp as ⟨hn,gs,gp,iso,act⟩
  dsimp only [moments] at pair
  ipra_rcases pair as ⟨hs,piv,_,_,_,_,near⟩
  exact OrbitTests.bound gs gp hs piv hn iso act big near h

theorem estimates (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (pair : Γ ⊢[PRAAx] a.moments S t) (diag : Γ ⊢[PRAAx] a.diagonal S t) :
    Γ ⊢[PRAAx] a.maps.estimates S t a.columns := by
  ipra_rcases a.span.laws hq hp as ⟨_,gs,gp,iso,act⟩
  dsimp only [moments] at pair
  ipra_rcases pair as ⟨hs,piv,r₁,r₂,one,two,near⟩
  have e := ProjectionData.preserves_of_estimates hq hp act r₁.andE₁ one
  have f := ProjectionData.preserves_of_estimates hq hp act r₂.andE₁ two
  exact orbitInputs_of_factors S cutoffCoordinate t gs gp hs piv (.eqRefl a.columns)
    iso e f act one two near diag

def tests (l : LocalLift 2) :=
  let e := a.span
  let M := a.first.regularProduct a.second e.N e.args
  (l.frame e).data Span.columnActions M (one*e.N) e.N (RationalProjectedEnergy.Regular.data one e.N e.args)
    (natCode e.N) a.Z e.target a.width

theorem every_prime (l : LocalLift 2) {I : Index 1} {A q c Y X k f J z B : PTm 1}
    (hq : Γ ⊢[PRAAx] le two a.span.q) (hp : Γ ⊢[PRAAx] le two a.span.p)
    (pair : Γ ⊢[PRAAx] a.moments S t)
    (lift : Γ ⊢[PRAAx] l.tests a.span I A q c Y X k f J z B (natCode a.span.N) a.Z a.width) :
    let e := a.span
    Γ ⊢[PRAAx] everyPrime I Span.actions A q c Y X k f J z B e.basis e.rows e.target e.N
      e.actionCode a.maps.projector a.Z a.width (a.tests l) := by
  intro e
  ipra_rcases a.span.laws hq hp as ⟨hn,gs,gp,iso,act⟩
  dsimp only [moments] at pair
  ipra_rcases pair as ⟨_,_,r₁,r₂,first,second,_⟩
  have idem := ProjectionData.pair_idempotent hq hp r₁ r₂ first second
  have expansion := ProjectionData.pair_expansion hq hp gs gp iso act r₁ r₂ first second
  have reg := central_laws (a.first.pairCoeff a.second) e.d e.f
    (a.first.pairArg a.second e.N e.args) hq hp
  exact everyPrime_of_projection (nat_nonzero _ hn) idem reg.andE₁ reg.andE₂ expansion
    (l.uniform e hq hp lift)

#print axioms diagonal_of_check
#print axioms estimates
#print axioms every_prime

end RegularProjection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
