import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTranslatedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMixedField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOneRecovery

/-! # The corrected determinant is fixed before choosing the mesh

Both blocks are made from coefficient lists and the marked column.
The relation is the normalized integral polynomial. The unit
corrections use the same companion moments on every grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 63000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open IntegerHankelRecovery (constantCode)
open PrincipalSlots (groupSize)
open RationalIntegerNormalization (integerCode)
open TerminalLatticeCyclic (moments normalized)
open TerminalLatticeSource (integers observed observed_agreement traceCost)
open TerminalThetaRows (width)
open TerminalTraceGram renaming Data → TraceData
open TerminalTraceOne (units observed_packet)

variable {M : PRAModel} {z : M.V} (y y' : PoolSide) (d : TraceData 1) (F r : PTm 1)

def fixedField : TerminalCorrectedGram.Data 1 :=
  let a := {d with group := groupSize (var 0)}
  let u := constantCode (moments F d.degree) d.degree (integerCode (ZT.ofNat one))
  { modulus := normalized F d.degree
    degree := d.degree
    left := a.fixedColumns (y.fixedFamily d F r)
    right := a.fixedColumns (y'.fixedFamily d F r)
    rowCount := d.rows*d.classes
    columnCount := d.columns
    entryDegree := width (pred d.degree)
    gamma := u
    volume := u }

def sampleTrace (μ : PTm 1) :=
  let a := {d with generator := observed F d.degree μ}
  pairData (y.table a r F μ) (y'.table a r F μ) (var 0) a r

def sampleField (μ : PTm 1) :=
  (units (sampleTrace y y' d F r μ)).field r

theorem fixed_determinant (T μ : PTm 1) (hx : dominatesAt M z (var 0))
    (hm : le one d.degree ∈ theory M z) (int : integers F d.degree ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (ht : lt two T ∈ theory M z)
    (fine : le (traceCost F d.degree (groupSize (var 0)*T)) μ ∈ theory M z)
    (left : le (y.stages F d.degree T) μ ∈ theory M z)
    (right : le (y'.stages F d.degree T) μ ∈ theory M z) :
    let g := sampleField y y' d F r μ
    let f := fixedField y y' d F r
    (g.A r ≐ f.A r ⋏ g.q r ≐ f.q r) ∈ theory M z := by
  intro g f
  let a := {d with group := groupSize (var 0), generator := observed F d.degree μ}
  have l := y.recover_family d hx hm int rank hr ht fine left
  have u := y'.recover_family d hx hm int rank hr ht fine right
  ipra_derive [hm,int,rank,l,u]
  have m := (observed_agreement F d.degree μ hm int rank).andE₂
  have v := observed_packet F d.degree μ hm int rank
  have hl := a.block_of_packets ((y.table d r F μ).packets (var 0) d r) r _ l
  have hu := a.block_of_packets ((y'.table d r F μ).packets (var 0) d r) r _ u
  have same := g.matrix_eq f r rfl rfl rfl rfl m hl hu v v
  exact .andI same (g.determinant_eq f r rfl same)

#print axioms fixed_determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
