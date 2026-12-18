import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSignedHeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexExceptions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormRows

/-! # The scalar comparison using the actual field norms

Determine both correction rows from the sample and obtain the local
index allowance from the level bounds. The only remaining finite
test in the sample argument concerns the uncorrected Gram. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Analysis.RationalValuationColumn (charges)
open TerminalIndexNorm (auxiliaryNorm volumeNorm normInput gramTests places_of_gram)
open TerminalIndexStack (powerBasis)
open TerminalLatticeSample (fixed)
open TerminalOriginalPrimeExponent (SourceData)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction translateCount)
open TerminalLatticeSample (Margins fieldInput liveEntries dimensions grid estimates frameChecks
  scalar11_of_signed_rows)
open TerminalRateAccount (rates)
open TerminalRateHeckeBudget (reserveChart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalTraceGram (Data)
open TerminalRateLevel (normalize)
open TerminalLongFormBudget (rankFactor)
open TerminalRateHeckeBudget (heights projectedCost geometry_of_heights)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M seed : PTm 1)

def normChart (o : SourceData) (P τ s r : PTm 1) (a : TerminalCorrectedGram.Data 1) :=
  (normInput o P τ s a (powerBasis a.degree)).chart r

theorem scalar11_of_gram (a : Data 1) (L r P τ s : PTm 1) (A : Arch) (W : ZB)
    (b : Margins) (J V u₀ i j l : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le one P)
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r a.columns)
    (frac : Γ ⊢[PRAAx] rankFraction S cutoffCoordinate t r a.columns)
    (count : Γ ⊢[PRAAx] translateCount S cutoffCoordinate t M τ s a.columns) :
    let x := cutoffCoordinate
    let D := normalize S x seed
    let p := level S x t D
    let o := data S x t M p
    let K := denominator S x t M
    let z := normChart o P τ s r (fixed a L r)
    let y := reserveChart z W
    let f := rates A K a.columns
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r f) → (Γ ⊢[PRAAx] le (grid a L r f b) u₀) →
    (Γ ⊢[PRAAx] estimates a L r f b u₀) → (Γ ⊢[PRAAx] frameChecks a L r b J V u₀ i) →
    (Γ ⊢[PRAAx] gramTests o τ s r (fixed a L r) (z.extent o)) →
    (Γ ⊢[PRAAx] projectedCost S t M D r y A) →
    (Γ ⊢[PRAAx] zle A.short (ZT.ofNat (rankFactor o.far o.base*TerminalAmountReserve.level S x t M))) →
    (Γ ⊢[PRAAx] heights S t M D r a.columns y A) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro x D p o K z y f field live dims hu upper frame localData cov short paid
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds S x t seed sources.andE₁ sources.andE₂ places
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have params := selected_parameters S x t M D s sources.andE₁ sources.andE₂ large orig div hM bounds
  have guards := params.andE₂.andE₂.andE₂.andE₂
  unfold TerminalLatticeSample.charges at guards
  ipra_rcases guards as ⟨digits,width,high,lifts,pos⟩
  have cap := TerminalIndexEffective.bound o P τ s s digits width high lifts pos
  let a₀ := fixed a L r
  have localProof := places_of_gram o P τ s r a₀ (powerBasis a.degree) field.andE₁ cap localData
  exact scalar11_of_signed_heights S t M seed a L r P τ s (powerBasis a.degree)
    (charges (auxiliaryNorm a₀) P) (charges (volumeNorm a₀) P) A W b J V u₀ i j l
    left right sources large div hM hp rank frac count
    field live dims hu upper frame localProof cov short paid

#print axioms scalar11_of_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
