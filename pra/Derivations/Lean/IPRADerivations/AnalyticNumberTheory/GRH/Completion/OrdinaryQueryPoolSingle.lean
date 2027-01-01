import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSelf

/-! # One observation mesh for the rank and the comparison

The regularity of the completed polynomial block gives a uniform
bound for the inverse Gram matrix. Budget for this bound first.
On the chosen mesh the right comparison then costs no error. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 63000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalRankNullityCriterion renaming rank → matrixRank
open GaussianRationalRankRowBound (rank_le_rows)
open PrincipalSlots (groupSize)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorGram (diagonalCost)
open TerminalGeneratorSchedule (resolution)
open TerminalLatticeSample (entryCap entryLoss inverseDemand inverseDemand_mono mesh_mono
  charge_mono fits fit_self fit_weaken)
open TerminalLatticeSource (gap integers radius traceCost)
open TerminalReferenceGram (budget filling_bound)
open TerminalTraceGram renaming Data → TraceData

variable (y y' : PoolSide) (d : TraceData 1) (F r J : PTm 1)

def singleDemand :=
  let H := radius F d.degree
  let Q := divisor (gap F d.degree)
  let B := comparisonHeight y y' d F
  let K := budget d.filling d.rows d.coordinates
  let a := {d with group := groupSize (var 0)}
  inverseDemand d.columns (y'.inverseBound d F r K)
    (diagonalCost (d.rows*d.classes) (entryLoss a H Q B K J) (entryCap a B K J))

def singleResolution :=
  resolution (divisor (gap F d.degree)) (singleDemand y y' d F r J)

def singleGrid :=
  let m := d.degree
  let T := succ two + TerminalGeneratorSchedule.charge m (radius F m)
    (divisor (gap F m)) (singleDemand y y' d F r J)
  let K := budget d.filling d.rows d.coordinates
  traceCost F m T + traceCost F m (groupSize (var 0)*T) + (y.stages F m T + y'.stages F m T) +
    y'.dualGrid d F r K

theorem single_bounds {Γ : List (Fm PTm 1)} (Y : PTm 1)
    (h : Γ ⊢[PRAAx] le (TerminalReferenceGram.height Y (d.rows*d.classes) d.columns)
      (y'.inverseBound d F r (budget d.filling d.rows d.coordinates))) :
    Γ ⊢[PRAAx] le (comparisonGrid y y' d F r Y J) (singleGrid y y' d F r J) ⋏
      le (comparisonResolution y y' d F r Y J) (singleResolution y y' d F r J) := by
  have p : Γ ⊢[PRAAx] le (comparisonDemand y y' d F r Y J) (singleDemand y y' d F r J) :=
    inverseDemand_mono _ _ h
  have t := add_le_add₂ (le_refl (succ two))
    (charge_mono d.degree (radius F d.degree) (divisor (gap F d.degree)) p)
  have stages (a : PoolSide) :=
    add_le_add₂ (mesh_mono F d.degree a.values t) (mesh_mono F d.degree a.weights t)
  refine .andI (le_trans ?_ (le_add_right _ _)) (add_le_add₂ (le_refl _) p)
  exact add_le_add₂ (add_le_add₂ (mul_le_mul_left _ t)
    (mul_le_mul_left _ (mul_le_mul_left _ t))) (add_le_add₂ (stages y) (stages y'))

theorem single_frame {M : PRAModel} {z : M.V} (u i : PTm 1)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hm : le one d.degree ∈ theory M z) (int : integers F d.degree ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z)
    (hb : le one d.rows ∈ theory M z) (hc : le one d.classes ∈ theory M z)
    (hs : le one d.support ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (hi : lt i d.degree ∈ theory M z) (reg : y'.regularBlock d F r ∈ theory M z)
    (hu : le (singleGrid y y' d F r J) u ∈ theory M z)
    (near : le d.columns (d.rows*d.classes) ∈ theory M z →
      fits true (y.reading d F r u i) (y'.reading d F r u i) (d.rows*d.classes)
      d.columns J (singleResolution y y' d F r J) ∈ theory M z) :
    let Y := y'.reading d F r u i
    (matrixRank Y (d.rows*d.classes) d.columns ≐ d.columns) ∈ theory M z ∧
      frameWitness (fixedField y y' d F r) Y (theory M z) := by
  intro Y
  let K := budget d.filling d.rows d.coordinates
  let R := comparisonResolution y y' d F r Y J
  obtain ⟨full,bound⟩ := y'.rank_and_height d F r K u i gen hx hm int rank hb hc hs hr
    (of_derivation .nil (filling_bound _ _ _)) hi reg (ipra_fact [hu] => le_trans (le_add_left _ _) hu)
  obtain ⟨grid,precision⟩ := mem_and_iff.mp (ipra_fact [bound] => single_bounds y y' d F r J Y bound)
  refine ⟨full,frame_of_label y y' d F r Y J gen hx hm int rank hr hb hs
    ⟨u,i,ipra_fact [grid,hu] => le_trans grid hu,hi,?_⟩⟩
  have hR : le one R ∈ theory M z :=
    of_derivation .nil (le_trans (Common.one_le_succ _) (le_add_right _ _))
  have hk := ipra_fact [full] =>
    le_congr full (.eqRefl _) (rank_le_rows Y (d.rows*d.classes) d.columns)
  ipra_derive [hR,precision,fit := near hk]
  exact .andI (fit_weaken true hR precision fit) (fit_self Y _ _ _ _ hR)

#print axioms single_bounds
#print axioms single_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
