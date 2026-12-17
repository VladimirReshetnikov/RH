import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateChainSurplus

/-! The orbit requirements imply both rank inequalities. Four estimates for the exact local bill suffice for the chain balance at the full margin. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalRateChainBalance (margin)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalLatticeSample (OrbitSample)
open SpreadGreedyStack (score rankBody)

variable {Γ : List (Fm PTm 1)}

variable {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}
variable {p : OrbitSample s t} {prime h k : PTm 1}

theorem Tests.rank_bounds (u : Tests s t Ω p prime h k)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one p.M)
    (orbit : Γ ⊢[PRAAx] TerminalLatticeSample.orbitRequirements s t p.M p.T u.numerator
      p.j₀ p.a.columns p.c p.z p.f u.orbitScale u.orbitMoment p.request) :
    Γ ⊢[PRAAx] le one p.r ⋏ le p.r p.a.columns := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have obs := SpreadRamifiedOrbit.observations s cutoffCoordinate t p.M (score p.T) (rankBody p.T)
    u.numerator p.a.columns p.c p.z p.f u.orbitScale u.orbitMoment p.y sources.andE₁ sources.andE₂ places orbit
  have b := SpreadGreedyScalar.selection s cutoffCoordinate t p.M (score p.T) (rankBody p.T)
    u.numerator p.a.columns p.d p.m p.f (succ p.z) u.orbitScale u.orbitMoment p.y
    sources.andE₁ sources.andE₂ places hB obs
  exact .andI b.andE₂.andE₁ b.andE₂.andE₂.andE₁

def countedVolumeBalance (s : Inputs) (t B D r v τ d : PTm 1) (z : Chart) (a : Arch) :=
  let x := cutoffCoordinate
  let P := level s x t D
  let o := data s x t B P
  let c := schedule s x t B P D r z
  let b := TerminalRateExactFees.budget a z o (denominator s x t B) c.mesh c.horizon
  TerminalRateVolumeBalance.countedEstimates s t B D c.mesh c.horizon r v τ d b z.auxiliary

theorem chain_of_counted_volume (B D r v τ d : PTm 1) (z : Chart) (a : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r v)
    (pay : Γ ⊢[PRAAx] countedVolumeBalance s t B D r v τ d z a) :
    Γ ⊢[PRAAx] countedChainBalance s t B D r v τ d z a := by
  let x := cutoffCoordinate
  let P := level s x t D
  let o := data s x t B P
  let c := schedule s x t B P D r z
  let b := TerminalRateExactFees.budget a z o (denominator s x t B) c.mesh c.horizon
  apply TerminalRateChainBalance.test_of_zero
  exact TerminalRateVolumeBalance.at_counted_discriminant s t B D (demand z o r (denominator s x t B))
    (z.extent o) r v τ d b z.auxiliary left right sources large div hB bounds rank pay

def volumeBalance (s : Inputs) (t B D r v d : PTm 1) (z : Chart) (a : Arch) :=
  countedVolumeBalance s t B D r v (SpreadGreedyScalar.translates s cutoffCoordinate t B v d) d z a

theorem chain_of_volume (B D r v d : PTm 1) (z : Chart) (a : Arch)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (rank : Γ ⊢[PRAAx] le one r ⋏ le r v)
    (pay : Γ ⊢[PRAAx] volumeBalance s t B D r v d z a) :
    Γ ⊢[PRAAx] chainBalance s t B D r v d z a :=
  chain_of_counted_volume B D r v (SpreadGreedyScalar.translates s cutoffCoordinate t B v d) d z a
    left right sources large div hB bounds rank pay

#print axioms chain_of_counted_volume
#print axioms Tests.rank_bounds
#print axioms chain_of_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
