import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountLibrary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountMeasured

/-! For both scalar observations, replace bounds on sampled values at every conjugate by two comparisons on the initial library. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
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
open TerminalLatticeSample (primarySide compile)
open TerminalModelNumerals (Generated)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {s : Inputs} {t : PTm 1}
variable {p : OrbitSample s t} {h k : PTm 1}

def entries (p : OrbitSample s t) (g v : Exponents) :=
  g.within p.data.generator p.data.degree p.L p.data.gamma ⋏
  v.within p.data.generator p.data.degree p.L p.data.volume

def quoted (p : OrbitSample s t) (c : ZT 1) (g v : Exponents) : Prices :=
  ⟨c,g.price (unitCost p),v.price (unitCost p)⟩

def determinants (p : OrbitSample s t) (a : Prices) :=
  let b := margins (a.arch p) (unitCost p) p.a.columns p.margins.filling
  let d := compile p.data p.L p.r p.u
  primarySide p.r b d d.conjugate ⋏ primarySide p.r b d d.original

theorem measured_of_entries (c : ZT 1) (g v : Exponents)
    (field : Γ ⊢[PRAAx] fieldInput p.data p.L p.r)
    (hd : Γ ⊢[PRAAx] le one (unitCost p)) (e : Γ ⊢[PRAAx] entries p g v)
    (det : Γ ⊢[PRAAx] determinants p (quoted p c g v)) :
    Γ ⊢[PRAAx] (quoted p c g v).measured p := by
  have rank := (TerminalLatticeSample.source_of_field _ _ _ field).andE₂.andE₂
  have scalar := library_price (Γ := Γ) p.data.generator p.data.degree p.L p.u
  exact .andI det.andE₁ (.andI det.andE₂
    (.andI (scalar p.data.gamma _ _ g field.andE₁ rank hd e.andE₁)
      (scalar p.data.volume _ _ v field.andE₁ rank hd e.andE₂)))

theorem Tests.measure {prime : PTm 1} (u : Tests s t (theory M x) p prime h k)
    (c : ZT 1) (g v : Exponents)
    (hd : le one (unitCost p) ∈ theory M x)
    (e : entries p g v ∈ theory M x)
    (det : determinants p (quoted p c g v) ∈ theory M x) :
    (quoted p c g v).measured p ∈ theory M x := by
  have use := prepend u.field <| prepend hd <| prepend e <| prepend det
    (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) use
    (measured_of_entries c g v (item use 0) (item use 1) (item use 2) (item use 3))

#print axioms measured_of_entries
#print axioms Tests.measure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
