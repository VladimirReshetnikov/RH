import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolRoot

/-! # Precision for a comparison with a fixed reference matrix

Compute the mesh only after fixing the reference Y. Use one budget for
both sides and allow arbitrary further refinement of the observation
mesh, independently of the solver's own denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open PrincipalSlots (groupSize)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorSchedule (resolution)
open TerminalLatticeSample (aligned entryCap entryLoss frameCap frameDemand inverseMesh pairFits)
open TerminalLatticeSource (gap integers radius traceCost)
open TerminalReferenceGram (budget filling_bound)
open TerminalTraceGram renaming Data → TraceData

def frameWitness (g : TerminalCorrectedGram.Data 1) (Y : PTm 1) (Ω : Set (Fm PTm 1)) :=
  ∃ E B R S j, le (frameDemand g Y E B) R ∈ Ω ∧
    le (inverseMesh g (frameCap g Y)) S ∈ Ω ∧ lt j g.degree ∈ Ω ∧
    aligned g Y E B R (entry (g.sampleList S) j) ∈ Ω

variable (y y' : PoolSide) (d : TraceData 1) (F r Y J : PTm 1)

def comparisonHeight :=
  groupSize (var 0) + (y.height F d.degree + y'.height F d.degree)

def comparisonDemand :=
  let H := radius F d.degree
  let Q := divisor (gap F d.degree)
  let B := comparisonHeight y y' d F
  let K := budget d.filling d.rows d.coordinates
  let a := {d with group := groupSize (var 0)}
  frameDemand (fixedField y y' d F r) Y (entryLoss a H Q B K J) (entryCap a B K J)

def comparisonResolution :=
  resolution (divisor (gap F d.degree)) (comparisonDemand y y' d F r Y J)

def comparisonGrid :=
  let m := d.degree
  let T := succ two + TerminalGeneratorSchedule.charge m (radius F m)
    (divisor (gap F m)) (comparisonDemand y y' d F r Y J)
  traceCost F m T + traceCost F m (groupSize (var 0)*T) + (y.stages F m T + y'.stages F m T)

def labelWitness (Ω : Set (Fm PTm 1)) :=
  ∃ μ i, le (comparisonGrid y y' d F r Y J) μ ∈ Ω ∧ lt i d.degree ∈ Ω ∧
    pairFits (sampleTrace y y' d F r μ) r i Y J (comparisonResolution y y' d F r Y J) ∈ Ω

theorem frame_of_label {M : PRAModel} {z : M.V} (gen : Generated M z)
    (hx : dominatesAt M z (var 0)) (hm : le one d.degree ∈ theory M z)
    (int : integers F d.degree ∈ theory M z) (rank : TerminalEulerRank.test F d.degree ∈ theory M z)
    (hr : le r d.columns ∈ theory M z) (hb : le one d.rows ∈ theory M z)
    (hs : le one d.support ∈ theory M z)
    (label : labelWitness y y' d F r Y J (theory M z)) :
    frameWitness (fixedField y y' d F r) Y (theory M z) := by
  obtain ⟨μ,i,fine,hi,pair⟩ := label
  let g := fixedField y y' d F r
  let p := comparisonDemand y y' d F r Y J
  let H := radius F d.degree
  let Q := divisor (gap F d.degree)
  let B := comparisonHeight y y' d F
  let K := budget d.filling d.rows d.coordinates
  let T := succ two + TerminalGeneratorSchedule.charge d.degree H Q p
  let R := resolution Q p
  let S := TerminalGeneratorProduct.demand d.degree H Q R + inverseMesh g (frameCap g Y)
  have ht : lt two T ∈ theory M z := of_derivation .nil (le_add_right _ _)
  have root := ipra_fact [hm,int,rank,ht,fine,hi] =>
    pool_root y y' d F r T μ p S i hm int rank ht
      (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) fine))
      (le_add_left _ _) (le_add_right _ _) hi
  obtain ⟨hj,point⟩ := mem_and_iff.mp root
  have read := pool_aligned y y' d F r T μ B K J i Y _ R gen hx hm int rank hr hb hs
    (of_derivation .nil (filling_bound _ _ _)) ht
    (ipra_fact [fine] => le_trans (le_add_left _ _) (le_trans (le_add_right _ _) fine))
    (ipra_fact [fine] => le_trans (le_add_right _ _) (le_trans (le_add_left _ _) fine))
    (ipra_fact [fine] => le_trans (le_add_left _ _) (le_trans (le_add_left _ _) fine))
    (of_derivation .nil (le_add_right _ _))
    (of_derivation .nil (le_trans (le_add_right _ _) (le_add_left _ _)))
    (of_derivation .nil (le_trans (le_add_left _ _) (le_add_left _ _))) point pair
  exact ⟨_,_,R,S,_,of_derivation .nil (le_add_left p _),of_derivation .nil (le_add_left _ _),
    hj,read⟩

#print axioms frame_of_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
