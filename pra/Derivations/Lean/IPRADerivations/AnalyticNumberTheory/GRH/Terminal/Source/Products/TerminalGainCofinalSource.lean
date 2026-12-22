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
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds nearRank auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_conductor fixed_scale_separation totalPlaceCount)
open PrimeRemainderCofinalWeightBase (logNumerator logDenominator)
open PrimeRemainderPairedNearBound (selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight split_weight_bounds)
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

/-- Each positive left modulus gives a positive total number of places. -/
theorem placeCount_positive (s : Inputs) (x t B P : PTm 1)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) :
    Γ ⊢[PRAAx] le one (data s x t B P).placeCount := by
  change Γ ⊢[PRAAx] le one (totalPlaceCount x * phi s.leftModulus)
  ipra_pos [CenteredGeometricPrimeModelGuard.totient_positive _ hq] using
    [totalPlaceCount, BehrendOriginalPlaces.coefficient, BehrendOriginalPlaces.l0]

/-- The common branch and row bounds at the actual near and far cutoffs.
These are independent of the later harmonic-logarithm mesh. -/
theorem geometry {Δ : List (Fm PTm 1)} (s : Inputs) (x t B P : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    let z := data s x t B P
    let r := auxiliaryRank x
    Δ ⊢[PRAAx] le (num 4) x ⋏ le r (num 3*pw x (num 5)) ⋏ le (z.lifts*z.lifts) (num 4*x) ⋏
      le z.rank (succ r) ⋏ le (pw x (num 124)) z.base ⋏ le (offWeight x z.far z.base) z.base ⋏
      le (pw two (num 34)) z.base ⋏ le (pw x (num 5)) r := by
  intro z r
  let b := z.base
  let W := (atNear s x t).geometry.scale
  let N := z.far
  let q := z.conductor
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases fixed_scale_separation s x t B srcF srcG large hB as ⟨hx,near,far,_,div,_⟩
  ipra_rcases admissible_rank_bounds x hx as ⟨_,hm,lo,hi,_⟩
  have xN : Δ ⊢[PRAAx] le x N := le_trans (le_base_pw (Common.one_le_succ (num 999999))) near
  have Nb : Δ ⊢[PRAAx] le N b := le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  have x124 : Δ ⊢[PRAAx] le (pw x (num 124)) b :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) (le_trans near Nb)
  ipra_rcases cofinal_guards s x t baseLarge as ⟨⟨low,_⟩,_,_,_,_,wide,_⟩
  have w₄ : Δ ⊢[PRAAx] le (num 4) W := le_trans (by ipra_le!) wide
  have x₄ : Δ ⊢[PRAAx] le (num 4) x :=
    le_trans w₄ (le_trans (le_base_pw (show Δ ⊢[PRAAx] le one (nearExponent t) by ipra_pos using [nearExponent])) low)
  have x₂ : Δ ⊢[PRAAx] le two x := le_trans (by ipra_le!) x₄
  have hq := (fixed_conductor s x t srcF srcG large).andE₁
  have weights := split_weight_bounds q x N b hq hx xN (le_trans hx (le_trans xN Nb)) div
  ipra_split!
  · exact x₄
  · exact hi
  · exact hm
  · exact Common.monus_le_self _ _
  · exact x124
  · exact weights.andE₂.andE₂.andE₂.andE₁
  · exact le_trans (pw_le_pw (num 34) x₂) (le_trans (pw_le_pw_exp hx (by ipra_le!)) x124)
  · exact lo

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
  ipra_rcases fixed_scale_separation s x t B srcF srcG large hB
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
