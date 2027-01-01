import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSelectedRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftOperator

/-! # Starting the operator test on selected columns

At each initial digit the class and residue programs supply a pair
of indices. Only their ranges and the width have to be checked here.
The source column index comes from the greedy selection. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalLiftPayload (Family)
open TerminalLiftPayload.Family (observationInput info)
open TerminalTraceGram (Data)

variable {N : PRAModel} {z : N.V} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def digits (N : PRAModel) (z : N.V) (R g u : PTm 2) :=
  ∀ l, lt l (inst2 R zero (var 0)) ∈ theory N z →
    (lt (inst2 g l (var 0)) w.src.classes ⋏ lt (inst2 u l (var 0)) (w.repeats S t D)) ∈ theory N z

theorem selected_operator (B M L : PTm 1) (s : Family) (R g u : PTm 2)
    (d : Data 1) (A T U V i j h τ a k W J E y : PTm 1) (out : ZT 1)
    (srcF : source S.leftModulus S.twist ∈ theory N z)
    (srcG : source S.rightModulus S.twist ∈ theory N z)
    (large : le (cutoffWithPrincipal S t) cutoffCoordinate ∈ theory N z)
    (hB : le one B ∈ theory N z) (hM : le one M ∈ theory N z)
    (horizon : le (M*succ (data S cutoffCoordinate t B zero).base) L ∈ theory N z)
    (hJ : le one J ∈ theory N z) (basic : w.basicData ∈ theory N z)
    (shape : w.sourceShape S t D ∈ theory N z) (lim : w.sourceLimits S t ∈ theory N z)
    (dim : (s.program.width (observationInput τ a W J E y i j h U (info d A T (var 0))) zero
      ≐ w.sourceWidth) ∈ theory N z)
    (hj : lt j (w.selectedRank S t D) ∈ theory N z) (range : w.digits S t D N z R g u) :
    let P := w.sourceFamily S t D s g u
    let r := TerminalLiftCredit.rate S cutoffCoordinate t M L J
    P.operatorTail N z d A T U V i j h (var 0) τ a k W J E y r out →
    P.operatorTest N z R d A T U V i j h (var 0) τ a k W J E y r out := by
  intro P r tail
  refine ⟨?_,tail⟩
  intro l hl
  ipra_derive [srcF,srcG,large,hB,hM,horizon,hJ,basic,shape,lim,dim,hj,row := range l hl]
  exact w.selected_rate S t D B M L s g u d A T τ a W J E y i j h U l
    srcF srcG large hB hM horizon hJ basic shape lim dim hj row.andE₁ row.andE₂

#print axioms selected_operator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
