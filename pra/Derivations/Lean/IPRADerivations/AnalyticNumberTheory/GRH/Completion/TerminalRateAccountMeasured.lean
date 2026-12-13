import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountSigned
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCalibration

/-! Price the two Gram determinants and both scalar multipliers at their observed signed bounds. Install these rates before allocating the final grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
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
open TerminalLatticeSample (Calibrated identifies)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {s : Inputs} {t : PTm 1}
variable {p : OrbitSample s t} {h k : PTm 1}

structure Prices where
  covolume : ZT 1
  gamma : ZT 1
  volume : ZT 1

def Prices.arch (a : Prices) (p : OrbitSample s t) :=
  quote (unitCost p) p.S p.q p.l a.covolume a.gamma a.volume

def Prices.install (a : Prices) (p : OrbitSample s t) : OrbitSample s t :=
  {p with rates := rates (a.arch p) (unitCost p) p.a.columns,
          b := margins (a.arch p) (unitCost p) p.a.columns zero}

def Prices.measured (a : Prices) (p : OrbitSample s t) :=
  observations p.data p.L p.r p.u (unitCost p) p.margins.filling (a.arch p)

theorem Prices.calibrated (a : Prices) (p : OrbitSample s t) (C X word prime : PTm 1)
    (ratio : le h (two*k) ∈ theory M x) (conj : identifies p C (theory M x))
    (win : window (data s cutoffCoordinate t p.M prime) ∈ theory M x) :
    let q := (a.install p).configure C X
    let o := data s cutoffCoordinate t p.M prime
    q.tracks word X ∈ theory M x → a.measured q ∈ theory M x →
    ∀ (u : Tests s t (theory M x) q prime h k), Uses (theory M x) Γ →
      (Γ ⊢[PRAAx] le one (unitCost q) ⋏
        rateReading q.data q.L q.r (rates (a.arch q) (unitCost q) q.a.columns) o
          u.F u.τ h k u.g u.w (unitCost q) u.extra
          (allowance s cutoffCoordinate t q.M q.r q.a.columns q.m zero zero zero)) →
      Nonempty (Calibrated s t (theory M x)) := by
  intro q o minor measured u use paid
  have max := maximal M x
  have pos := close max use (positive (a.arch q) (unitCost q) q.a.columns paid.andE₁)
  have caps := close max (prepend measured use)
    (primary q.data q.L q.r q.u (unitCost q) q.margins.filling q.S q.q q.l
      a.covolume a.gamma a.volume paid.andE₁.wk .hyp0)
  refine ⟨⟨a.install p,C,X,word,p.M,prime,h,k,u.hM,And.left win,ratio,conj,minor,?_⟩⟩
  exact ⟨u.numerator,u.orbitScale,u.orbitMoment,zero,zero,zero,u.j,u.j',u.F,u.τ,u.g,u.w,
    unitCost q,u.extra,u.hM,u.orbit,u.cellIndex,u.occupied,u.support,pos,u.hF,close max use paid.andE₁,
    u.group,u.rows,u.cols,u.orth,u.field,u.live,caps,u.label,u.probes,close max use paid.andE₂⟩

#print axioms Prices.calibrated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
