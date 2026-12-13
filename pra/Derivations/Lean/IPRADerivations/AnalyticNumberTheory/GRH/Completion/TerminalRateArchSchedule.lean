import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateArchRows

/-! The height denominator is computed before the mesh demand. At the
resulting clocks a single comparison against the diagram prices pays
the original signed check for the actual determinant columns. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateArchSchedule

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainScalarMeshBudget (rate)
open TerminalOrbitCeiling (selected target)
open TerminalOrbitComparison (Columns)
open TerminalRateArchRows (width credit)
open TerminalRateClearing (coefficient denominator)
open TerminalRateLevel (normalize)
open TerminalRateResidual (ceiling)
open TerminalRateSchedule (price)
open TerminalSourceMeshPrice (check)

variable {Γ : List (Fm PTm 1)}

def test (s : Inputs) (t B D M L : PTm 1) (r : PTm 1) (cost creditLimit : ZT 1) :=
  let x := cutoffCoordinate
  let z := data s x t B (level s x t D)
  let d := denominator s x t B
  let J := rate z.far*coefficient s x t
  check z r d one (width s x t L*J) M L cost creditLimit (credit s x t B D M L)

def balance (s : Inputs) (t B D M L : PTm 1) (a : Columns) (cost : ZT 1) :=
  test s t B D M L (selected s t B a) cost (ceiling s t B a)

theorem reduce (s : Inputs) (t B D A N : PTm 1) (r : PTm 1) (cost creditLimit : ZT 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level s x t D
    let z := data s x t B p
    let d := denominator s x t B
    let fee := price s x t B p D A N
    (Γ ⊢[PRAAx] test s t B D fee.mesh fee.horizon r cost creditLimit) →
    (Γ ⊢[PRAAx] check z r d one (rate z.far*coefficient s x t) fee.mesh fee.horizon
      cost creditLimit (TerminalRateResidual.credit s x t B p fee.mesh fee.horizon)) := by
  intro x p z d fee h
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t D (succ A) N sources.andE₁ sources.andE₂ places
  have arch := TerminalRateArchRows.at_discriminant s x t B D fee.mesh fee.horizon left
    sources.andE₁ sources.andE₂ large div hB bounds clock.andE₁ clock.andE₂.andE₁
  exact TerminalRateArchCredit.apply_credit z r d (rate z.far*coefficient s x t)
    fee.mesh fee.horizon _ cost creditLimit _ _ arch.andE₁ arch.andE₂ h

theorem at_price (s : Inputs) (t B seed A N : PTm 1) (a : Columns) (cost : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := level s x t D
    let z := data s x t B p
    let d := denominator s x t B
    let fee := price s x t B p D A N
    (Γ ⊢[PRAAx] balance s t B D fee.mesh fee.horizon a cost) →
    (Γ ⊢[PRAAx] le one d ⋏ check z (selected s t B a) d one fee.divisor fee.mesh fee.horizon
      cost (target s t B a zero zero zero) fee.gain) := by
  intro x D p z d fee h
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have bounds := TerminalRateLevel.bounds s x t seed sources.andE₁ sources.andE₂ places
  have paid := reduce s t B D A N (selected s t B a) cost (ceiling s t B a) left
    sources large div hB bounds h
  exact .andI (TerminalRateClearing.exact_scale s x t B sources.andE₁ sources.andE₂ places hB).andE₁
    (TerminalRateResidual.at_columns s t B p fee.mesh fee.horizon a cost right
      sources.andE₁ sources.andE₂ places hB paid)

#print axioms reduce
#print axioms at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateArchSchedule
