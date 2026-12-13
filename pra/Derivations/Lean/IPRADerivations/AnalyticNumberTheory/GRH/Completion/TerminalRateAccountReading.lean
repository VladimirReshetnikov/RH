import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountUpper

/-! Pass the centered balance through the cofinal comparison in the theory of the generator. Both the sample precision and the denominator are computed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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

variable {Γ : List (Fm PTm 1)}

variable {s : Inputs} {t : PTm 1} {M : PRAModel} {x : M.V}
variable {p : OrbitSample s t} {prime h k : PTm 1}

def Tests.extra (u : Tests s t (theory M x) p prime h k) :=
  let o := data s cutoffCoordinate t p.M prime
  precision (chart p.data p.L p.r o u.F u.τ h k u.g u.w) o p.r (unitCost p)

theorem Tests.read (u : Tests s t (theory M x) p prime h k) (I : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (f : source s.leftModulus s.twist ∈ theory M x) (d : source s.rightModulus s.twist ∈ theory M x)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ theory M x)
    (hp : window (data s cutoffCoordinate t p.M prime) ∈ theory M x)
    (cost : u.affordable I ∈ theory M x) :
    le one (unitCost p) ∈ theory M x ∧
    rateReading p.data p.L p.r (rates (budget p) (unitCost p) p.a.columns)
      (data s cutoffCoordinate t p.M prime) u.F u.τ h k u.g u.w (unitCost p) u.extra
      (allowance s cutoffCoordinate t p.M p.r p.a.columns p.m zero zero zero) ∈ theory M x := by
  have use := prepend f <| prepend d <| prepend large <| prepend u.hM <| prepend hp <|
    prepend u.field <| prepend u.hF <| prepend cost (by simp [Uses] : Uses (theory M x) [])
  have a := item use
  have hd := (exact_scale s cutoffCoordinate t p.M (a 0) (a 1) (a 2) (a 3)).andE₁
  have hm := (source_of_field p.data p.L p.r (a 5)).andE₁
  exact ⟨close (maximal M x) use hd,close (maximal M x) use
    (cofinal s cutoffCoordinate t p.M prime I p.r p.m p.data p.L u.F u.τ h k u.g u.w
      (budget p) left right (.andI (a 0) (a 1)) (a 2) (a 3) (a 4) hm (a 6) (a 7))⟩

#print axioms Tests.read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
