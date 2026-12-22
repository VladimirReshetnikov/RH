import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCofinal

/-! Use the original rounded source exponents with both power and degree equal to one. The determinant estimate includes the full finite-place corrections. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalAmountReserve (allowances error level)
open TerminalJoinNearBound (rankFraction translateCount shortPosHalf shortNegHalf
  near_scalar_at_short_halves)
open TerminalSignedProducer (difference)
open TerminalPlaceCeiling (top bottom)
open TerminalCompletionNormHeight (normHeightNumerator normHeightDenominator)
open GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleConductor (selected_conductor)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (fixed_place_ratio radix_room totalPlaceCount)
open TerminalGainCofinalSource (data)
open TerminalGainPrice (at_variable)
open TerminalGainTable (table)
open TerminalGainWeight (column column_reads)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateSchedule (price scheduled window)
open TerminalSourceBudget (weights rounding support rounded)
open TerminalSourceCredit (count)
open TerminalSourceGain (copiesAt mesh)
open TerminalSourceMeshPrice (check at_gain)

variable {Γ : List (Fm PTm 1)}

variable (s : Inputs) (t B P I r : PTm 1)

def entries :=
  let z := data s cutoffCoordinate t B P
  table (copiesAt z r) (count z) (count z) (var 0)

def schedule :=
  let x := cutoffCoordinate
  let z := data s x t B P
  price s x t B P I (mesh z r (count z) (denominator s x t B)) (count z)

def estimate (u : ZT 1) :=
  let x := cutoffCoordinate
  product (entries s t B P r) (count (data s x t B P)) (denominator s x t B) u

theorem source_guards
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s cutoffCoordinate t B P
    Γ ⊢[PRAAx] le one z.conductor ⋏ le one z.near ⋏ le z.near z.far ⋏
      le one z.base ⋏ dvd (z.conductor*z.far) z.base := by
  intro z
  let x := cutoffCoordinate
  let a := (atNear s x t).geometry.scale
  let places := length z.places
  let c := totalPlaceCount x
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t floor (radix_room s x t large)
  have Q := selected_conductor s x t places c a sources.andE₁ sources.andE₂ floor
    ratio.andE₁ (le_refl a) ratio.andE₂
  ipra_rcases selected_scale_separation s x t places c a B sources.andE₁ sources.andE₂ floor
    ratio.andE₁ (le_refl a) ratio.andE₂ hB as ⟨hx,pwBound,_,baseBound,div,_⟩
  have hN := le_trans (le_base_pw (Common.one_le_succ (num 999999))) pwBound
  have hb := le_trans (Common.one_le_succ (num 4)) baseBound
  exact .andI Q.andE₁ (.andI hx (.andI hN (.andI hb div)))

theorem at_source_with_room (v τ : PTm 1) (u observed : ZT 1) (k : ℕ)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B P))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ one v)
    (bound : Γ ⊢[PRAAx] estimate s t B P r observed)
    (allow : Γ ⊢[PRAAx] zle observed (increased s t B r u k)) :
    let x := cutoffCoordinate
    let z := data s x t B P
    let p := schedule s t B P I r
    (Γ ⊢[PRAAx] check z r (denominator s x t B) one p.divisor p.mesh p.horizon
      u (target s t B r v τ one) p.gain) →
    (Γ ⊢[PRAAx] scalarPrice s t B k) := by
  intro x z p pay
  let D := denominator s x t B
  let M := p.mesh
  let L := p.horizon
  let N := count z
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ large hB).andE₁
  have fund := scheduled s x t B P I (mesh z r N D) N left right sources large hB win
  unfold TerminalRateSchedule.funded at fund
  ipra_rcases fund as ⟨hM,hL,paid,hJ,loss,gain⟩
  ipra_rcases source_guards s t B P sources large hB as ⟨hQ,hx,hN,hb,div⟩
  have cmp := at_gain z r D one p.divisor M L u _ p.gain hQ hx hN hb div win.andE₁
    hJ gain pay
  have hF : Γ ⊢[PRAAx] le one z.baseLogDen := factorial_positive _
  have short := TerminalSourceGain.copied z (weights z M L) r N M L D _ (rounding z M L) _
    hF (support z M L hQ hx hN hb div) (le_refl _) (rounded z M L win.andE₁)
    (TerminalSourceCredit.cleared z (weights z M L) r D (Products.fact L) _ (rounding z M L) _
      hF loss cmp)
  have logs := column_reads (Γ := Γ) M L N (var 0)
  simp only [at_variable] at logs
  exact scalar_with_room s t B r v τ one (entries s t B P r) N D u observed k
    sources large hB hr fit rank steps hd bound allow
    (TerminalGainPrice.price (copiesAt z r) (column M L) N N (var 0) D one one M L one u _
      hd (le_refl _) (le_refl _) hM hL (le_congr (.eqRefl _) (one_mul M).eqSymm paid) logs short)

theorem at_source_ten (v τ : PTm 1) (u : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B P))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ one v)
    (bound : Γ ⊢[PRAAx] estimate s t B P r u) :
    let x := cutoffCoordinate
    let z := data s x t B P
    let p := schedule s t B P I r
    (Γ ⊢[PRAAx] check z r (denominator s x t B) one p.divisor p.mesh p.horizon
      u (target s t B r v τ one) p.gain) →
    (Γ ⊢[PRAAx] scalarAtCutoff s t B) := by
  intro x z p pay
  refine at_source_with_room s t B P I r v τ u u 1 left right sources large hB win hr fit rank
    steps bound ?_ pay
  exact le_increased _ _ _ _ _ _

#print axioms at_source_with_room

theorem at_source (v τ : PTm 1) (u : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B P))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ one v)
    (bound : Γ ⊢[PRAAx] estimate s t B P r u) :
    let x := cutoffCoordinate
    let z := data s x t B P
    let p := schedule s t B P I r
    (Γ ⊢[PRAAx] check z r (denominator s x t B) one p.divisor p.mesh p.horizon
      u (target s t B r v τ one) p.gain) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t B) := by
  intro x z p pay
  exact ScalarElevenCofinal.scalar11_of_scalar s t B
    (at_source_ten s t B P I r v τ u left right sources
      large hB win hr fit rank steps bound pay)

#print axioms source_guards
#print axioms at_source_ten
#print axioms at_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
