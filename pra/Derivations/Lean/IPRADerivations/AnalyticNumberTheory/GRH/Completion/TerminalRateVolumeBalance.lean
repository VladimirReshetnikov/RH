import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeLog

/-! Replace the mesh balance by a combined charge and an index bound evaluated
at the same clocks. All rank, log, loss and arithmetic clearing factors
in the comparison are the ones used by the ordinary endpoint.
The same translate count enters the index and the residual allowance.
The scheduled count is a specialization. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeBalance

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SpreadGreedyScalar (translates)
open SpreadRamifiedOrbit (count)
open TerminalAmountReserve (level)
open TerminalGainArchActualPrice (horizonDemand)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainScalarAmounts (errorUnit)
open TerminalGainWeight (column)
open TerminalJoinNearBound (charge loss)
open TerminalLocalHeight (Budget)
open TerminalOrbitCeiling (selected)
open TerminalOrbitComparison (Columns)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateBudget (padded)
open TerminalRateCancellation (keep)
open TerminalRateChainBalance (balance)
open TerminalRateClearing (common denominator)
open TerminalRateDirection (amount jets periodAt)
open TerminalRateLevel (normalize)
open TerminalRateResidual (ceiling)
open TerminalRateSchedule (price)
open TerminalRateVolumeReserve (retained)

variable {Γ : List (Fm PTm 1)}

/-- Charge only the translates actually used by the selection. -/
abbrev countedIndexAt (s : Inputs) (t B τ d : PTm 1) :=
  charge s cutoffCoordinate t B τ d

def indexAt (s : Inputs) (t B v d : PTm 1) :=
  let x := cutoffCoordinate
  charge s x t B (translates s x t B v d) d

def index (s : Inputs) (t B : PTm 1) (a : Columns) :=
  indexAt s t B a.target (count a.blocks a.interior a.factors)

def countedEstimates (s : Inputs) (t B D M L : PTm 1) (r v τ d : PTm 1) (b : Budget) (u : PTm 1) :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t D
  let z := data s x t B p
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t D M L) (x*z.base)
  TerminalRateVolumeCancellation.tests b u r v z.far z.base
    (level s x t B) (loss s x t B) (countedIndexAt s t B τ d) (denominator s x t B)
    E (fact L) (fact z.far) z.lifts (x*z.base) z.rank (totalPlaceCount x) H (jets s x t B D M L)
    (logNum M (fact L) p) (amount s x t B D M L)

def estimates (s : Inputs) (t B D M L : PTm 1) (r v d : PTm 1) (b : Budget) (u : PTm 1) :=
  countedEstimates s t B D M L r v (translates s cutoffCoordinate t B v d) d b u

def tests (s : Inputs) (t B D M L : PTm 1) (a : Columns) (b : Budget) (u : PTm 1) :=
  estimates s t B D M L (selected s t B a) a.target (count a.blocks a.interior a.factors) b u

theorem at_counted_discriminant (s : Inputs) (t B D demand N : PTm 1) (r v τ d : PTm 1) (b : Budget) (u : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r v) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] countedEstimates s t B D fee.mesh fee.horizon r v τ d b u) →
    (Γ ⊢[PRAAx] TerminalRateChainBalance.test s t B D fee.mesh fee.horizon r ((padded b).total u)
      (TerminalRateResidual.allowance s x t B r v τ d) zero) := by
  intro x p fee h
  let M := fee.mesh
  let L := fee.horizon
  let z := data s x t B p
  let F := fact L
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let H := jet M L E (periodAt s x t D M L) (x*z.base)
  let U := allUnits z (column M L) z.far (var 0)
  let K := denominator s x t B
  let ℓ := level s x t B
  let c := totalPlaceCount x
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have win := (TerminalRateSelected.selected s x t B D sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂).andE₂.andE₂.andE₂
  have clock := TerminalGainArchSharedClock.paid s x t D (succ demand) N sources.andE₁ sources.andE₂ places
  have gap := TerminalRateDirection.at_discriminant s x t B D M L left sources.andE₁ sources.andE₂
    large div hB bounds clock.andE₁ clock.andE₂.andE₁
  have meet := TerminalRateVolumeCancellation.cancel b u r v z.far z.base ℓ (loss s x t B)
    (countedIndexAt s t B τ d) K E F (fact z.far) z.lifts (x*z.base) z.rank c H (jets s x t B D M L)
    (logNum M F p) (amount s x t B D M L) U (common s x t)
    (keep (errorUnit (atNear s x t) (length z.places) c x z.baseLogNum)) rank.andE₂ gap.andE₁ h
  have reserve := TerminalRateVolumeReserve.cofinal s x t B r right sources.andE₁ sources.andE₂ places hB rank.andE₁
  have hM : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ demand) clock.andE₂.andE₂.andE₁
  have horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L := clock.andE₂.andE₁
  have fit : Γ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L :=
    le_trans (mul_le_mul_left M (le_trans (le_add_left _ _) (le_add_right _ _))) horizon
  have pay := TerminalRateVolumeLog.cofinal s x t B p M L right sources.andE₁ sources.andE₂
    places six hB hM win fit
  exact TerminalRateVolumeFees.settle z r ℓ K (retained s x t B) E M L f c H U
    ((padded b).total u) (TerminalRateResidual.allowance s x t B r v τ d)
    meet reserve pay.andE₁ pay.andE₂.andE₁ pay.andE₂.andE₂

theorem at_discriminant (s : Inputs) (t B D demand N : PTm 1) (r v d : PTm 1) (b : Budget) (u : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r v) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] estimates s t B D fee.mesh fee.horizon r v d b u) →
    (Γ ⊢[PRAAx] TerminalRateChainBalance.test s t B D fee.mesh fee.horizon r ((padded b).total u)
      (TerminalRateResidual.allowance s x t B r v (translates s x t B v d) d) zero) :=
  at_counted_discriminant s t B D demand N r v (translates s cutoffCoordinate t B v d)
    d b u left right sources large div hB bounds rank

theorem at_price (s : Inputs) (t B seed demand N : PTm 1) (a : Columns) (b : Budget) (u : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (rank : Γ ⊢[PRAAx] le one (selected s t B a) ⋏ le (selected s t B a) a.target) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := TerminalGainArchCofinal.level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] tests s t B D fee.mesh fee.horizon a b u) →
    (Γ ⊢[PRAAx] balance s t B D fee.mesh fee.horizon a ((padded b).total u) zero) := by
  intro x D p fee
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact at_discriminant s t B D demand N (selected s t B a) a.target (count a.blocks a.interior a.factors)
    b u left right sources large div hB (TerminalRateLevel.bounds s x t seed sources.andE₁ sources.andE₂ places) rank

#print axioms at_counted_discriminant
#print axioms at_discriminant
#print axioms at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeBalance
