import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCoefficientSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountChecks

/-! Use the supplied field and level bounds to discharge the local price caps for the two assigned scalar rows in the pointed theory. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item Prices Tests)
open TerminalLatticeSample (OrbitSample identifies)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)
open TerminalIndexCofinal (copiesAt)
open SpreadGreedyScalar (translates)
open TerminalRateAccount (quoted entries determinants Exponents budget unitCost)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)

variable {Γ : List (Fm PTm 1)}

def assignedRows {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
    {Ω : Set (Fm PTm 1)} {p : OrbitSample s t} {h k : PTm 1}
    (u : Tests s t Ω p (fieldPrime s t) h k) : Prop :=
  let o := data s cutoffCoordinate t p.M (fieldPrime s t)
  u.g = TerminalRateAccount.row o u.F one ∧
  u.w = TerminalRateAccount.row o u.F p.a.columns

def localCosts {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
    {Ω : Set (Fm PTm 1)} {p : OrbitSample s t} {h k : PTm 1}
    (u : Tests s t Ω p (fieldPrime s t) h k) (c : ZT 1) (g v : Exponents) :=
  let o := data s cutoffCoordinate t p.M (fieldPrime s t)
  let z := TerminalRateAccount.chart p.data p.L p.r o u.F u.τ h k u.g u.w
  TerminalRateAccount.checks s t p.M (fieldDiscriminant s) p.r p.a.columns z p.S p.q p.l c g v

theorem costs_of_local {M : PRAModel} {x : M.V} (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (guard : r.supplyGuard t ∈ theory M x) :
    let s := r.movingInputs
    let T := movingOrder t
    ∀ {p : OrbitSample s T} {h k : PTm 1} (u : Tests s T (theory M x) p (fieldPrime s T) h k),
      assignedRows u → ∀ (c : ZT 1) (g v : Exponents), localCosts u c g v ∈ theory M x →
        u.costs (fieldDiscriminant s) ((quoted p c g v).arch p) ∈ theory M x := by
  intro s T p h k u rows c g v pay
  have right : r.movingInputs.rightModulus = one := by
    simp only [OrdinaryInvolutionQueryRule.Request.movingInputs,NearRowsBlockGrid.liftInputs,
      OrdinaryInvolutionQueryRule.Request.queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have bounds := field_of_supply r t hN
  have use := prepend pay <| prepend u.field <| prepend u.hF <| prepend u.hM <|
    prepend guard (by simp [Uses] : Uses (theory M x) [])
  have supply := item use 4
  have src := r.supply_sources t
  let o := data s cutoffCoordinate T p.M (fieldPrime s T)
  let z := TerminalRateAccount.chart p.data p.L p.r o u.F u.τ h k u.g u.w
  refine close (maximal M x) use (TerminalRateAccount.geometry_of_checks s T p.M
    (fieldDiscriminant s) p.r p.a.columns z p.S p.q p.l c g v (query_modulus r) right
    src.wk.wk.wk.wk supply.andE₂.andE₂ supply.andE₂.andE₁ (item use 3)
    (.andI bounds.andE₁.wk.wk.wk.wk bounds.andE₂.andE₁.wk.wk.wk.wk)
    (Common.one_le_mul _ _ (item use 1).andE₁ (item use 2)) ?_ rfl (item use 0))
  refine TerminalRateAccount.assigned_rows z o p.a.columns
    (TerminalRateAccount.scale_positive s cutoffCoordinate T p.M (fieldPrime s T)) ?_ ?_
  · exact congrArg ZB.ofNat rows.1
  · exact congrArg ZB.ofNat rows.2

#print axioms costs_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
