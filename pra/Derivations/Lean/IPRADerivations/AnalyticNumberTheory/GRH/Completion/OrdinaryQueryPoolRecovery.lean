import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMixedFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePure

/-! # Mesh-independent coefficients in the ordinary query

The marked kernel supplies the common group column. The two lists
on a side contribute the translated responses and the shared support.
No approximation test for the signed column is used in this identity. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrincipalSlots (first second width places groupSize markedWeight markedParameter)
open TerminalCoefficientColumn (column fixedWeights kernel_recovery)
open TerminalLatticeSample (sharedFamily mixed_family faithful_pool generator)
open TerminalLatticeSource (integers observed traceCost)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} {F m T μ r : PTm 1}

def groupColumn (F m : PTm 1) :=
  fixedWeights markedWeight F m (groupSize (var 0)) (inst1 markedParameter (var 0))

theorem recover_group (hx : dominatesAt M z (var 0))
    (hm : le one m ∈ theory M z) (int : integers F m ∈ theory M z)
    (rank : TerminalEulerRank.test F m ∈ theory M z) (ht : lt two T ∈ theory M z)
    (fine : le (traceCost F m (groupSize (var 0)*T)) μ ∈ theory M z) :
    let x : PTm 1 := var 0
    let G := groupSize x
    let C := column markedWeight m G (inst1 markedParameter x)
    (TerminalTracePacket.weights (observed F m μ) m C G ≐ groupColumn F m) ∈ theory M z := by
  intro x G C
  ipra_derive [hm,int,rank,ht,fine,bd := hx.principal_parameters.1,pr := hx.marked_kernel,
    hg := hx.group_size_pos]
  have hd := Common.one_le_mul _ _ hg (le_trans Common.one_le_two (le_of_lt ht))
  have a := generator F m (G*T) μ hm int rank hd fine
  exact kernel_recovery (d := inst1 width x) (f := inst1 places x)
    (q := inst1 first x) (p := inst1 second x) F μ hm int rank bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁
    pr.andE₁ pr.andE₂ ht (le_refl _) a.andE₂.andE₂.andE₂.andE₂.andE₂

namespace PoolSide

variable (y : PoolSide) (d : TraceData 1)

def fixedFamily (F r : PTm 1) :=
  sharedFamily y.values y.weights y.responses y.support (groupColumn F d.degree) d.degree
    d.classes d.coordinates d.columns (groupSize (var 0)) d.support r

theorem recover_family (hx : dominatesAt M z (var 0))
    (hm : le one d.degree ∈ theory M z) (int : integers F d.degree ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (ht : lt two T ∈ theory M z)
    (fine : le (traceCost F d.degree (groupSize (var 0)*T)) μ ∈ theory M z)
    (stages : le (y.stages F d.degree T) μ ∈ theory M z) :
    let x : PTm 1 := var 0
    let a := {d with group := groupSize x, generator := observed F d.degree μ}
    let P := (y.table d r F μ).packets x d r
    (a.packets P r ≐ y.fixedFamily d F r) ∈ theory M z := by
  intro x a P
  ipra_derive [hm,int,rank,hr,stages,e := recover_group hx hm int rank ht fine]
  have v := faithful_pool F d.degree y.values T μ hm int rank (le_trans (le_add_right _ _) stages)
  have s := faithful_pool F d.degree y.weights T μ hm int rank (le_trans (le_add_left _ _) stages)
  exact mixed_family y.responses y.support d.classes d.coordinates d.support v s e hr

end PoolSide

#print axioms recover_group
#print axioms PoolSide.recover_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
