import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountInstall

/-! Read signed archimedean estimates directly. In particular the volume component may be negative even when every finite correction is nonnegative. -/

set_option autoImplicit false
set_option maxHeartbeats 2270000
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
open TerminalTraceGram (Data)
open TerminalIndexCofinal (copiesAt)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalRateSchedule (window)
open TerminalLatticeSample (OrbitSample Readings fieldInput orbitRequirements allowance rateReading)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {s : Inputs} {t : PTm 1}
variable {p : OrbitSample s t} {h k : PTm 1}

def Tests.costs {Ω : Set (Fm PTm 1)} {P : PTm 1} (u : Tests s t Ω p P h k) (D : PTm 1) (a : Arch) :=
  let o := data s cutoffCoordinate t p.M P
  geometry s t p.M D p.r p.a.columns (chart p.data p.L p.r o u.F u.τ h k u.g u.w) a

theorem Tests.read_geometry (D : PTm 1) (a : Arch)
    (u : Tests s t (theory M x) p (level s cutoffCoordinate t D) h k)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one p.M)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t p.M (level s cutoffCoordinate t D)))
    (field : Γ ⊢[PRAAx] fieldInput p.data p.L p.r)
    (hp : Γ ⊢[PRAAx] le one u.F)
    (orbit : Γ ⊢[PRAAx] orbitRequirements s t p.M p.T u.numerator p.j₀ p.a.columns
      p.c p.z p.f u.orbitScale u.orbitMoment p.request)
    (fit : Γ ⊢[PRAAx] le (u.τ*k) (copiesAt s t p.M p.a.columns p.m))
    (pay : Γ ⊢[PRAAx] u.costs D a) :
    let o := data s cutoffCoordinate t p.M (level s cutoffCoordinate t D)
    Γ ⊢[PRAAx] le one (unitCost p) ⋏
      rateReading p.data p.L p.r (rates a (unitCost p) p.a.columns) o
        u.F u.τ h k u.g u.w (unitCost p) u.extra
        (allowance s cutoffCoordinate t p.M p.r p.a.columns p.m zero zero zero) := by
  intro o
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have rank := u.rank_bounds sources large hB orbit
  have volume := volume_of_geometry s t p.M D p.r p.a.columns p.m p.data p.L u.F u.τ h k u.g u.w a
    left right sources large div hB bounds field.andE₁ hp fit pay
  have chain := chain_of_volume p.M D p.r p.a.columns p.m _ a
    left right sources large div hB bounds rank volume
  have paid := of_chain s t p.M D p.r p.a.columns p.m _ a left sources large div hB bounds chain
  exact .andI (TerminalRateClearing.exact_scale s cutoffCoordinate t p.M
    sources.andE₁ sources.andE₂ places hB).andE₁
    (cofinal s cutoffCoordinate t p.M _ D p.r p.m p.data p.L u.F u.τ h k u.g u.w
      a left right sources places hB win field.andE₁ hp paid)

#print axioms Tests.read_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
