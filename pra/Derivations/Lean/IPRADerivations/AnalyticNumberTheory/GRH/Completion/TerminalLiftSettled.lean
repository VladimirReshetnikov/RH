import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabels

/-! Compute the column price, source bound and signed branching
bound from the actual level. No separate comparison of the diagram
with the matrix budget is needed at the selected columns. An
optional source cost changes the total and the initial allowance
together, leaving the jet and restriction rates fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSettled

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (placePeriod admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagram (payload terms at_source)
open TerminalLiftGrants (restrict fits)
open TerminalLiftKernel.Program (allowance)
open TerminalLiftPayload (funds)
open TerminalLiftRateChoice (chosen selected response)
open TerminalLiftScaledRows (enough)
open TerminalRateBudget (scale scale_positive)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirectionBalance (diagram branch)

variable {Γ : List (Fm PTm 1)}

structure Price where
  x : PTm 1
  k : PTm 1
  f : PTm 1
  F : PTm 1
  P : PTm 1
  R : PTm 1
  debit : PTm 1
  H : PTm 1
  y : PTm 1
  credit : Option (PTm 1)

namespace Price

variable (p : Price)

def E := levelPower p.f
def Y := succ (succ (pw p.x (num 60)))
def total := match p.credit with
  | none => p.R
  | some C => p.R+C

def rate := chosen p.x p.k p.f p.F p.P p.E p.total p.debit p.H
def input (u : PTm 1) := match p.credit with
  | none => TerminalLiftGrants.source p.x (scale p.H u)
  | some C => TerminalLiftCredit.initial p.x (scale p.H u) (p.E*p.F) C

def output (u : PTm 1) := restrict p.x p.k p.f p.F p.P p.E p.debit (scale p.H u)

def paid (u : PTm 1) :=
  zle (ZT.ofNat (p.E*p.F)*p.rate)
    (ZT.ofNat p.H*(ZT.ofNat (p.total+p.E*branch p.x p.k p.f p.F p.P)-ZT.ofNat p.debit)) ⋏
  funds p.k p.x (scale p.H u) (p.E*p.F) p.y (p.input u) (p.output u) (allowance p.H u p.Y p.rate)

theorem pay (u : PTm 1) (hx : Γ ⊢[PRAAx] le (num 3) p.x)
    (hk : Γ ⊢[PRAAx] le (p.k*p.k) (num 4*p.x))
    (hh : Γ ⊢[PRAAx] le one p.H) (hd : Γ ⊢[PRAAx] le one (p.E*p.F))
    (hr : Γ ⊢[PRAAx] ap2 (sumF terms) p.k p.y ≐ p.R) :
    Γ ⊢[PRAAx] p.paid u := by
  refine .andI (selected p.x p.k p.f p.F p.P p.E p.total p.debit p.H hd) ?_
  unfold input rate total
  cases p.credit with
  | some C =>
    exact TerminalLiftCredit.funded p.x p.k p.f p.F p.P p.E p.R p.debit p.H u p.y C hx hk hh hd hr
  | none =>
    have room := fits p.x p.k p.f p.F p.P p.E p.debit p.H u hx hk hh hd
    refine .andI (scale_positive p.H u hh) (.andI hd ?_)
    ipra_rw [hr] using [enough]
    exact response p.x p.k p.f p.F p.P p.E p.R p.debit p.H u _ _ hd room

end Price

def actual (s : Inputs) (x t B D M L : PTm 1) : Price :=
  let q := level s x t D
  let z := data s x t B q
  let f := fullCount s.leftModulus x
  let P := logNum M (fact L) q
  ⟨x,z.lifts,f,fact L,P,diagram s x t B D M L,levelPower f*(x*z.base)*totalPlaceCount x*P,
    denominator s x t B,payload s x t B D M L,none⟩

theorem settled_with (s : Inputs) (x t B D M L u : PTm 1) (credit : Option (PTm 1))
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] ({actual s x t B D M L with credit := credit} : Price).paid u := by
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,hp,ha,_⟩
  have hx : Γ ⊢[PRAAx] le (num 3) x := le_trans (le_trans (by ipra_le!) ha)
    (le_trans (le_base_pw (Common.one_le_succ (num 2499))) hp)
  have rank := admissible_rank_bounds x (le_trans (Common.one_le_succ two) hx)
  have hh := (exact_scale s x t B sources.andE₁ sources.andE₂ large hB).andE₁
  have hc : Γ ⊢[PRAAx] le one (conductor s.leftModulus x) := by
    ipra_pos [sources.andE₁.andE₁] using [conductor,placePeriod]
  have hf := totient_positive _ hc
  have hd := Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two hf) (factorial_positive L)
  let p : Price := {actual s x t B D M L with credit := credit}
  exact p.pay u hx rank.andE₂.andE₁ hh hd (at_source s x t B D M L)

theorem settled (s : Inputs) (x t B D M L u : PTm 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] (actual s x t B D M L).paid u :=
  settled_with s x t B D M L u none sources large hB

#print axioms Price.pay
#print axioms settled_with
#print axioms settled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSettled
