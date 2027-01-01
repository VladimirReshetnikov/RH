import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchOperator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftResponseBudget

/-! # Discharging all bounds at the last observation

Use the scaled restriction, radius one and a single precision for
the whole table. For a nonempty list of paths the residual test
is just the entrywise comparison with the filled trace column. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianMatrixEnergy (initialDim)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalCoefficientColumn (filledResponse)
open TerminalGainArchActualPrice (meshFloor)
open TerminalLiftCredit (adjusted widthProgram queryReader)
open TerminalLiftKernel (Program)
open TerminalLiftPayload (Family rates)
open TerminalLiftPayload.Family (info observationInput read labelReader responsePrecision response_budget)
open TerminalLiftResidual (close)
open TerminalLiftTuple (count)
open TerminalRateBudget (scale scale_positive)
open TerminalRateClearing (exact_scale)
open TerminalRateJetPrice (diagramClocks)
open TerminalTraceGram (Data)

def accurate (F : Family) (d : Data 1) (A T U V i j h τ a k W J D y : PTm 1) :=
  let w := info d A T (var 0)
  let x := observationInput τ a W J D y i j h U w
  let Z := F.program.singleJet.withRates rates
  let C := filledResponse (matrix d.filling d.rows d.coordinates) V d.degree i
    d.rows d.coordinates d.support
  let P := read F.projection i j h U w
  close C (Z.restrict x k P d.rows) d.rows a zero one (read F.precision i j h U w)

variable {M : PRAModel} {z : M.V} (s : Inputs) (x t B I K L v mask Y : PTm 1) (H c : PTm 2)

def projected (W rows : PTm 1) (P : Program) : Family :=
  let p := adjusted s x t B I K L
  let J := scale p.H v
  ⟨{P with dim := initialDim widthProgram (queryReader W)}, projection s x t mask Y H c,
    one, outputReader (responsePrecision rows J (p.input v) (p.output v))⟩

theorem projected_end (W : PTm 1) (P : Program) (R : PTm 2)
    (d : Data 1) (A T U V i j h τ a : PTm 1)
    (reader : P.radix = labelReader R)
    (srcF : source s.leftModulus s.twist ∈ theory M z)
    (srcG : source s.rightModulus s.twist ∈ theory M z)
    (six : dvd (num 6) s.leftModulus ∈ theory M z)
    (large : le (cutoffWithPrincipal s t) x ∈ theory M z)
    (hB : le one B ∈ theory M z)
    (mesh : le (meshFloor s x t) K ∈ theory M z)
    (clocks : diagramClocks s x t I K L ∈ theory M z)
    (hy : le (divisor s x t I) Y ∈ theory M z)
    (rows : (d.rows ≐ lowerWidth s x t mask) ∈ theory M z) :
    let p := adjusted s x t B I K L
    let J := scale p.H v
    let F := projected s x t B I K L v mask Y H c W d.rows P
    le one (count R (var 0) p.k) ∈ theory M z →
    accurate F d A T U V i j h τ a p.k x J (p.E*p.F) p.y ∈ theory M z →
    F.operatorEnd M z d A T U V i j h (var 0) τ a p.k x J (p.E*p.F) p.y (p.input v) (p.output v) := by
  intro p J F hc near
  have hJ : le one J ∈ theory M z := by
    ipra_derive [srcF,srcG,large,hB]
    exact scale_positive p.H v (exact_scale s x t B srcF srcG (le_trans (le_add_right _ _) large) hB).andE₁
  have budget := ipra_fact [hJ,hc] => response_budget F.program R d A T U i j h τ a p.k x J
    (p.E*p.F) p.y (p.input v) (p.output v) reader hJ hc
  have unit : read F.radius i j h U (info d A T (var 0)) = one := by
    rw [show F.radius = one from rfl]
    simp only [TerminalLiftPayload.Family.read,inst2,one,PTm.subst_succ,PTm.subst_zero]
  dsimp only [Family.operatorEnd]
  rw [unit]
  refine ⟨?_,?_,near,?_⟩
  · ipra_derive [srcF,srcG,six,large,hB,mesh,clocks,hy,rows]
    exact projection_gain s x t B I K L v mask Y H c W τ a i j h U d A T srcF srcG six large hB mesh clocks hy rows
  · ipra_derive [budget]
    exact budget.andE₁
  · ipra_derive [budget]
    exact budget.andE₂

#print axioms projected_end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
