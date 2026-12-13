import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountReading

/-! Install the rates using the expanded library before allocating the inverse height or evaluating the greedy request. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalLatticeSample (OrbitSample Readings localCheck fieldInput liveEntries)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalRateSchedule (window)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (allowance rateReading source_of_field)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalContext (Uses close)
open TerminalRateClearing (exact_scale)
open TerminalLatticeSample.Pairing (doubled)

variable {Γ : List (Fm PTm 1)}

variable {s : Inputs} {t : PTm 1} {M : PRAModel} {x : M.V}
variable {p : OrbitSample s t} {prime h k : PTm 1}

def install (p : OrbitSample s t) (C : PTm 1) : OrbitSample s t :=
  let a := budget (doubled p C p.L₀)
  {p with rates := rates a (unitCost p) p.a.columns,
          b := margins a (unitCost p) p.a.columns zero}

def ready (p : OrbitSample s t) (C X : PTm 1) :=
  (install p C).configure C X

theorem Tests.readings (gen : Generated M x) (p : OrbitSample s t) (C X : PTm 1)
    (u : Tests s t (theory M x) (ready p C X) prime h k) (I : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (f : source s.leftModulus s.twist ∈ theory M x) (d : source s.rightModulus s.twist ∈ theory M x)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ theory M x)
    (hp : window (data s cutoffCoordinate t p.M prime) ∈ theory M x)
    (cost : u.affordable I ∈ theory M x) :
    Nonempty (Readings s t (theory M x) (ready p C X) (data s cutoffCoordinate t p.M prime) h k) := by
  obtain ⟨hd,pay⟩ := u.read I left right f d large hp cost
  have pos := close (maximal M x) (prepend hd (by simp [Uses] : Uses (theory M x) []))
    (positive (budget (ready p C X)) (unitCost p) p.a.columns .hyp0)
  have caps := u.upper_ready gen hd rfl rfl
  exact ⟨⟨u.numerator,u.orbitScale,u.orbitMoment,zero,zero,zero,u.j,u.j',u.F,u.τ,u.g,u.w,
    unitCost p,u.extra,u.hM,u.orbit,u.cellIndex,u.occupied,u.support,pos,u.hF,hd,u.group,
    u.rows,u.cols,u.orth,u.field,u.live,caps,u.label,u.probes,pay⟩⟩

#print axioms Tests.readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
