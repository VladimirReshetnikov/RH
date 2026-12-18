import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyBudgetPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformPool

/-! # Entrywise prices from the scheduled ramification allowance

Use the local block tests already required for the determinant index.
The same allowance bounds the first support column without an extra
factor of the step count or a valuation scan on the measured pool. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open Primes (prime)
open RationalGreedySubspaceSelection (subst_greedyBasis subst_greedyRank)
open RationalLocalClearing (greedy_allowance_price)
open RationalLocalClearing.Readout (inverse_le)
open RationalMatrixAlgebra (matMul matEq identityMat subst_matEq subst_matMul subst_identityMat)
open RationalPrimeValuation (value)
open RationalSymmetricFactorization (subst_symmetric subst_positivePivots)
open SignedGammaWindowSelection.Grid (scalarAt)
open SpreadColumnBasis (source_room)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (BasisExponents)
open TerminalIndexStack.BasisExponents (first inverse)
open TerminalIndexStack.ThetaCosts (atExceptions)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)}

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D A B X Y J : PTm 1)

def blockPrice :=
  let a := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  price (sourceIndex a) a.placeCount w.maps.width

def scheduledTests :=
  w.atRatios S t D A B X Y (BasisExponents.poolTests w.profile w.frame.cut A B X Y
    (w.selectedRank S t D) (w.selectedBasis S t D) (var 0) (var 1)
    (w.basisAllowance S t D) (w.readerPrice J) (w.blockPrice S t D))

theorem scheduled_prices
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D))
    (inv : Γ ⊢[PRAAx] matEq (matMul J w.maps.measurement w.maps.target w.maps.rows w.maps.target)
      (identityMat w.maps.target) w.maps.target w.maps.target)
    (h : Γ ⊢[PRAAx] w.orbitData S t D) :
    Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      zle (value (var 0) (inverse w.profile w.src.tests.target (var 0) (var 1))) (w.readerPrice J) ⋏
      zle (value (var 0) (first w.profile (var 0) (var 1) (scalarAt (w.selectedBasis S t D) (var 1))))
        (w.readerPrice J + ZT.ofNat (w.blockPrice S t D))) := by
  dsimp only [orbitData,basicData,sourceShape,matrixData] at h
  ipra_rcases h as ⟨basic,shape,_,tests⟩
  ipra_rcases basic as ⟨_,_,hs,hv,hn,_⟩
  ipra_rcases shape as ⟨cell,occupied,hk,hh,dim,rows,boxes⟩
  have hf := (places_at S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
    sources.andE₁ sources.andE₂ large).andE₁
  have room := source_room cell occupied hk hf hh rows boxes
  have costs := all_budgets w.maps.G dim room tests
  ipra_enter [hp] with [hs,hv,hn,hr,inv] using [subst_symmetric,subst_positivePivots,
    subst_matEq,subst_matMul,subst_identityMat]
  unfold first inverse
  rw [show (var 1 : PTm 2) = Syn.shift (var 0 : PTm 1) from rfl]
  simp only [TerminalWeightedWitness.read]
  simp only [selectedBasis,selectedRank,Syn.shift,subst_greedyBasis,subst_greedyRank] at hr ⊢
  have a := greedy_allowance_price (Syn.shift (w.scheduledSteps S t D)) hp hs hv hn
    (costs.allOpen.wk.impE hp) inv (le_refl one) hr
  exact .andI (inverse_le hp a.andE₁ (tests.allOpen.wk.impE hp).andE₂.andE₁ inv) a.andE₂

theorem numeric_of_schedule
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D))
    (inv : Γ ⊢[PRAAx] matEq (matMul J w.maps.measurement w.maps.target w.maps.rows w.maps.target)
      (identityMat w.maps.target) w.maps.target w.maps.target)
    (h : Γ ⊢[PRAAx] w.orbitData S t D)
    (src : Γ ⊢[PRAAx] w.scheduledTests S t D A B X Y J) :
    Γ ⊢[PRAAx] w.numericTests S t D A B X Y := by
  have prices := w.scheduled_prices S t D J sources large hr inv h
  unfold numericTests atRatios atExceptions
  ipra_enter [hi,hp,bad]
  exact BasisExponents.numeric_of_pool w.profile w.frame.cut A B X Y
    (w.selectedRank S t D) (w.selectedBasis S t D) w.src.tests.target
    (p := var 0) (x := var 1) (z := w.basisAllowance S t D)
    (prices.allOpen.wk.wk.wk.impE hp) (((src.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms scheduled_prices
#print axioms numeric_of_schedule

end OrbitWitness

namespace RegularWitness

variable (w : RegularWitness) (S : Inputs) (t D A B X Y : PTm 1)

def scheduledTests :=
  w.ratioTestsAt S t D A B X Y (w.orbit.packetExponents S t D A B X Y)
    (w.orbit.scheduledTests S t D A B X Y w.projection.span.reader)

theorem determinant_of_schedule
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (src : Γ ⊢[PRAAx] w.scheduledTests S t D A B X Y) :
    Γ ⊢[PRAAx] (w.computedRatios S t D A B X Y).determinantTests S t D := by
  have rank := (w.orbit.rank_bounds S t D left sources large div bounds h).andE₁
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  apply w.determinant_of_places S t D A B X Y (w.orbit.packetExponents S t D A B X Y) src
  intro _ tests
  exact w.orbit.localBasis_of_numeric S t D A B X Y
    (w.orbit.numeric_of_schedule S t D A B X Y w.projection.span.reader sources places rank
      w.projection.span.reader_left h tests)

#print axioms determinant_of_schedule

end RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
