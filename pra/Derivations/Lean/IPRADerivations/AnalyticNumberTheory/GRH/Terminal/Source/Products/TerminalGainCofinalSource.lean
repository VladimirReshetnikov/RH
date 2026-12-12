import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassNumerator

/-! The gain source at the actual cofinal cutoff, with the original
selected field, place weights and number of lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleMultiple (weightBase)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalWeightBase (logNumerator logDenominator)
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainClassFold (unitRows)
open TerminalGainPlaceMembership (distinct)
open TerminalGainSelectedCount (members)

variable {Γ : List (Fm PTm 1)}

def data (s : Inputs) (x t B P : PTm 1) : SourceData :=
  let Q := conductor s.leftModulus x
  let p := fixedPlaces s x t
  let c := totalPlaceCount x
  let N := selectedCutoff (atNear s x t) (length p) c
  { twist := s.twist
    modulus := s.leftModulus
    conductor := Q
    places := p
    near := x
    far := N
    base := weightBase Q N
    lifts := nearRank x
    rank := monus (succ (auxiliaryRank x)) (nearRank x)
    placeCount := c*phi s.leftModulus
    exceptionPrime := P
    baseLogNum := logNumerator B Q N
    baseLogDen := logDenominator B N }

def ready (s : SourceData) (c : PTm 1) : Fm PTm 1 :=
  Primes.prime s.twist ⋏ (par s.twist ≐ one) ⋏ le (num 3) s.modulus ⋏ le two s.conductor ⋏
  dvd s.modulus s.conductor ⋏ le one s.near ⋏ le s.near s.far ⋏ le one s.base ⋏
  dvd (s.conductor*s.far) s.base ⋏ (s.conductor ≐ c*s.modulus) ⋏
  unitRows s.modulus s.conductor ⋏ distinct s.places ⋏ members s.modulus s.conductor s.places

theorem cofinal_ready (s : Inputs) (x t B P : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (h3 : Γ ⊢[PRAAx] le (num 3) s.leftModulus)
    (h4 : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus) (h6 : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    Γ ⊢[PRAAx] ready (data s x t B P) (totalPlaceCount x) := by
  let z := data s x t B P
  let a := (atNear s x t).geometry.scale
  let u := length z.places
  let c := totalPlaceCount x
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  ipra_rcases selected_scale_separation s x t u c a B srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂ hB
    as ⟨hx,hnear,_,hb,hdiv,_⟩
  have hq := le_trans (le_succ_self two) h3
  have hQ := le_trans hq
    (TerminalGainConductorUnits.conductor_divides_power s.leftModulus x srcF.andE₁ h6).andE₁
  have div := TerminalGainConductorUnits.divides_conductor s.leftModulus x srcF.andE₁
  have hN := le_trans (le_base_pw (Common.one_le_succ (num 999999))) hnear
  have hB' := le_trans (Common.one_le_succ (num 4)) hb
  have fibre := TerminalGainCofinalPlaces.fibre_read (Γ := Γ) s.leftModulus x
  have units := TerminalGainCofinalPlaces.lifted_units s.leftModulus x hq h6
  have places := TerminalGainCofinalPlaces.place_guards s x t large srcF.andE₁ h4
  unfold ready
  ipra_split!
  · exact srcF.andE₂.andE₁
  · exact srcF.andE₂.andE₂.andE₁
  · exact h3
  · exact hQ
  · exact div
  · exact hx
  · exact hN
  · exact hB'
  · exact hdiv
  · exact fibre
  · exact units
  · exact places.andE₁
  · exact places.andE₂

#print axioms cofinal_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
