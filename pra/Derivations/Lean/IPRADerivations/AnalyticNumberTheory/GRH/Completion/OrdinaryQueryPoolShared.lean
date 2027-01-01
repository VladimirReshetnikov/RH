import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolAlignment
import IPRADerivations.Core.SpecializeTactic

/-! # Reading a fixed polynomial table at an independently chosen root

Sample the translated pool at mesh u and use the observed root with the
same label at mesh v. Only u has to pay for recovering the coefficients.
Both meshes must meet the requested comparison precision. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 72000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrincipalSlots (groupSize)
open TerminalCrossStack (stack)
open TerminalGeneratorFilling (filling rect)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorRank (denominator)
open TerminalLatticeSample (at_source entryCap entryLoss fit_self generator tableAt)
open TerminalLatticeSource (gap integers observed observed_labels radius traceCost)
open TerminalTraceGram renaming Data → TraceData
open private change_block from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameReadings

def sharedAccuracy (F m R : PTm 1) :=
  succ two + (denominator m (radius F m) (divisor (gap F m)) + R)

private theorem shared_query {Γ : List (Fm PTm 1)} (F m u v i R : PTm 1)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (hi : Γ ⊢[PRAAx] lt i m)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le R u) (hv : Γ ⊢[PRAAx] le R v)
    (fine : Γ ⊢[PRAAx] le (traceCost F m (sharedAccuracy F m R)) u) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.query (observed F m u) m (radius F m)
      (divisor (gap F m)) (sharedAccuracy F m R) i (entry (observed F m v) i) R := by
  let D := denominator m (radius F m) (divisor (gap F m))
  have pay : Γ ⊢[PRAAx] le D (sharedAccuracy F m R) := le_trans (le_add_right D R) (le_add_left _ _)
  have res : Γ ⊢[PRAAx] le R (sharedAccuracy F m R) := le_trans (le_add_left R D) (le_add_left _ _)
  have tr := generator F m _ u hm int rank (le_trans hR res) fine
  have labels := observed_labels F m R v u hm rank hR hv hu
  ipra_specialize labels at i as close with [hi] using [TerminalLatticeChart.labels]
  unfold TerminalGeneratorSchedule.traces at tr
  ipra_rcases tr as ⟨len,hH,hQ,images,sep,err⟩
  unfold TerminalGeneratorProjection.query
  ipra_split! <;> assumption

variable {M : PRAModel} {z : M.V} (y : PoolSide) (d : TraceData 1) (F : PTm 1)

def sharedGrid (R : PTm 1) :=
  let T := sharedAccuracy F d.degree R
  traceCost F d.degree (groupSize (var 0)*T) + y.stages F d.degree T + R

def sharedHeight := groupSize (var 0) + y.height F d.degree

def sharedError (K : PTm 1) :=
  entryLoss {d with group := groupSize (var 0)} (radius F d.degree) (divisor (gap F d.degree))
    (y.sharedHeight d F) K zero

def sharedCap (K : PTm 1) :=
  entryCap {d with group := groupSize (var 0)} (y.sharedHeight d F) K zero

theorem shared_reading (r K u v i R : PTm 1) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hm : le one d.degree ∈ theory M z) (int : integers F d.degree ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z) (hb : le one d.rows ∈ theory M z)
    (hs : le one d.support ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates K ∈ theory M z)
    (hi : lt i d.degree ∈ theory M z) (hR : le one R ∈ theory M z)
    (hu : le (y.sharedGrid d F R) u ∈ theory M z) (hv : le R v ∈ theory M z) :
    let f := fixedField y y d F r
    let t := sampleTrace y y d F r u
    let w := entry (observed F d.degree v) i
    rect (stack false f.right f.entryDegree f.rowCount f.columnCount w)
      (tableAt t r t.original i) f.rowCount f.columnCount (y.sharedError d F K) (y.sharedCap d F K) R
      ∈ theory M z := by
  intro f t w
  let T := sharedAccuracy F d.degree R
  have ht : lt two T ∈ theory M z := of_derivation .nil (le_add_right _ _)
  have fine : le (traceCost F d.degree (groupSize (var 0)*T)) u ∈ theory M z :=
    ipra_fact [hu] => le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hu)
  have stages : le (y.stages F d.degree T) u ∈ theory M z :=
    ipra_fact [hu] => le_trans (le_add_left _ _) (le_trans (le_add_right _ _) hu)
  have src := y.pool_sources d F r T u (y.sharedHeight d F) gen hx hm int rank hr ht fine stages
    (of_derivation .nil (le_add_right _ _)) (of_derivation .nil (le_add_left _ _))
  have recov := y.recover_family d hx hm int rank hr ht fine stages
  have q := ipra_fact [hm,int,rank,hi,hR,hu,hv,stages] =>
    shared_query F d.degree u v i R hm int rank hi hR (le_trans (le_add_left _ _) hu) hv
      (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) stages))
  ipra_derive [q,hb,hs,hr,hf,src,hR,recov]
  have read := at_source false _ _ t.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ zero _
    q hb hs hr hf src (fit_self _ _ _ _ _ hR)
  exact change_block false _ _ _ _ _ _ _ _ (t.block_of_packets t.original r _ recov) read

#print axioms shared_query
#print axioms shared_reading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
