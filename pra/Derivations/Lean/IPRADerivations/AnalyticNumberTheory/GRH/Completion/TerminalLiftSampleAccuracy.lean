import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMarkedPath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPathImage

/-! # A single coordinate test for the sampled program

The path and source-space conditions follow from the program itself.
The remaining hypothesis here identifies the selected observation
with the signed integral branch applied to the computed coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianMatrixColumn (column)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalCoefficientColumn (observations)
open TerminalLiftCredit (Samples adjusted)
open TerminalLiftKernel (Program)
open TerminalLiftPayload (rates)
open TerminalLiftPayload.Family (info read observationInput)
open TerminalRateBudget (scale)
open TerminalTraceGram (Data)

variable {M : PRAModel} {z : M.V} (s : Inputs) (x t B I K L v : PTm 1) (ε : PTm 2)

theorem sampled_accurate (b : Samples) (W : PTm 1) (F : Program) (Y c u : PTm 2)
    (profile : Data 1) (A T U V i j h τ a : PTm 1)
    (gen : Generated M z)
    (hw : (W ≐ one) ∈ theory M z)
    (srcF : source s.leftModulus s.twist ∈ theory M z)
    (srcG : source s.rightModulus s.twist ∈ theory M z)
    (six : dvd (num 6) s.leftModulus ∈ theory M z)
    (large : le (cutoffWithPlaces s t) x ∈ theory M z)
    (hB : le one B ∈ theory M z) (ha : lt a profile.support ∈ theory M z) :
    let d := markedTrace s x t profile
    let p := adjusted s x t B I K L
    let J := scale p.H v
    let f := b.columnProgram s x t I W F Y c u
    let G := projected s x t B I K L v ε W d.rows f
    let w := info d A T (var 0)
    let o := observationInput τ a x J (p.E*p.F) p.y i j h U w
    let Z := G.program.singleJet.withRates rates
    let e := read ε i j h U w
    let C := readSource s x t (Z.sum o p.k) one
    column (observations V d.degree i d.coordinates d.support) a
      (branchCoordinates s x t I e C d.coordinates one) d.coordinates ∈ theory M z →
    accurate G d A T U V i j h τ a p.k x J (p.E*p.F) p.y ∈ theory M z := by
  intro d p J f G w o Z e C output
  have paths := b.column_paths s x t I W F Y c u B K L J (p.E*p.F) τ a i j h U d A T
    gen hw srcF srcG six large
  ipra_derive [srcF,srcG,six,large,hB,ha,paths,output]
  exact marked_path_accurate s x t B I K L v ε W f profile A T U V i j h τ a
    srcF srcG six large hB ha paths output

#print axioms sampled_accurate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
