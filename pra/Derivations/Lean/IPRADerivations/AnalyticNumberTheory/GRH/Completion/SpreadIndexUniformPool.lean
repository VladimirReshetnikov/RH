import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPoolPrices

/-! # Local determinant bounds directly on the scheduled input pool

Read the original measurement and a single rational left inverse before
selection. The actual translates are integral combinations in measurement
coordinates at every prime. Their prices therefore apply to the selected
prefix independently of the greedy choices or their number. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param subst_greedyBasis
  subst_greedyRank)
open RationalLocalClearing.Readout (scaleCost poolCost uniform_prices)
open RationalMatrixAlgebra (matMul matEq identityMat subst_matEq subst_matMul subst_identityMat)
open RationalPrimeValuation (value)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (BasisExponents)
open TerminalIndexStack.BasisExponents (first inverse)
open TerminalIndexStack.ThetaCosts (atExceptions)
open private selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D A B X Y J : PTm 1)

def inputPool :=
  let b := w.maps
  let a := w.src
  let f := (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)).placeCount
  let proj := matMul b.E b.F b.target b.target b.target
  pool a.shape a.rows a.cell a.Y a.X a.size f (interior S cutoffCoordinate t D)
    a.classes proj b.Z b.target b.width

private theorem param_eq : selectedParam w S t D =
    greedy199Param w.maps.G zero (w.inputPool S t D) w.maps.target w.maps.width w.maps.actionCode := rfl

def readerPrice :=
  scaleCost (var 0) (Syn.shift J) (Syn.shift w.maps.target) (Syn.shift w.maps.rows)

def poolPrice :=
  let b := w.maps
  poolCost (var 0) (Syn.shift b.measurement) (Syn.shift (w.inputPool S t D))
    (Syn.shift b.rows) (Syn.shift b.target) (Syn.shift b.width)

def poolTests :=
  w.atRatios S t D A B X Y (BasisExponents.poolTests w.profile w.frame.cut A B X Y
    (w.selectedRank S t D) (w.selectedBasis S t D) (var 0) (var 1)
    (w.basisAllowance S t D) (w.readerPrice J) (w.poolPrice S t D))

theorem numeric_of_pool (hs : Γ ⊢[PRAAx] symmetric w.maps.G w.maps.target)
    (hv : Γ ⊢[PRAAx] positivePivots w.maps.G w.maps.target)
    (hn : Γ ⊢[PRAAx] le one w.maps.order)
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D))
    (inv : Γ ⊢[PRAAx] matEq (matMul J w.maps.measurement w.maps.target w.maps.rows w.maps.target)
      (identityMat w.maps.target) w.maps.target w.maps.target)
    (read : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ w.src.tests.target.checks w.maps.translations (var 0)
      (Syn.shift w.maps.measurement) (Syn.shift w.maps.rows) (Syn.shift w.maps.target)
      (Syn.shift w.maps.order) (Syn.shift w.maps.actionCode)))
    (src : Γ ⊢[PRAAx] w.poolTests S t D A B X Y J) :
    Γ ⊢[PRAAx] w.numericTests S t D A B X Y := by
  have price : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
        zle (value (var 0) (inverse w.profile w.src.tests.target (var 0) (var 1))) (w.readerPrice J) ⋏
        zle (value (var 0) (first w.profile (var 0) (var 1) (scalarAt (w.selectedBasis S t D) (var 1))))
          (w.readerPrice J + ZT.ofNat (w.poolPrice S t D))) := by
    ipra_enter [hp] with [hs,hv,hn,hr,inv] using [subst_symmetric,subst_positivePivots,subst_matEq,
      subst_matMul,subst_identityMat]
    have h := uniform_prices (Syn.shift (w.inputPool S t D)) (Syn.shift w.maps.width)
      (Syn.shift (w.scheduledSteps S t D)) hp hs hv hn (read.allOpen.wk.impE hp) inv
    unfold first inverse
    rw [show (var 1 : PTm 2) = Syn.shift (var 0 : PTm 1) from rfl]
    simp only [TerminalWeightedWitness.read]
    simp only [selectedBasis,selectedRank,param_eq,Syn.shift,subst_greedyBasis,subst_greedyRank,
      subst_greedy199Param,PTm.subst_zero] at hr ⊢
    exact h hr
  unfold numericTests atRatios atExceptions
  ipra_enter [hi,hp,bad]
  exact BasisExponents.numeric_of_pool w.profile w.frame.cut A B X Y
    (w.selectedRank S t D) (w.selectedBasis S t D) w.src.tests.target
    (p := var 0) (x := var 1) (z := w.basisAllowance S t D)
    (price.allOpen.wk.wk.wk.impE hp) (((src.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms numeric_of_pool

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D A B X Y : PTm 1)

/-- Use the same rational reader at all exceptional primes. -/
def poolTests :=
  w.ratioTestsAt S t D A B X Y (w.orbit.packetExponents S t D A B X Y)
    (w.orbit.poolTests S t D A B X Y w.projection.span.reader)

theorem determinant_of_pool
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q)
    (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (hr : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D))
    (src : Γ ⊢[PRAAx] w.poolTests S t D A B X Y) :
    Γ ⊢[PRAAx] (w.computedRatios S t D A B X Y).determinantTests S t D := by
  let e := w.projection.span
  ipra_rcases e.laws hq hp as ⟨hn,gs,gp,_⟩
  apply w.determinant_of_places S t D A B X Y (w.orbit.packetExponents S t D A B X Y) src
  intro _ tests
  exact w.orbit.localBasis_of_numeric S t D A B X Y
    (w.orbit.numeric_of_pool S t D A B X Y e.reader gs gp hn hr e.reader_left (e.every_prime hq hp) tests)

#print axioms determinant_of_pool

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
