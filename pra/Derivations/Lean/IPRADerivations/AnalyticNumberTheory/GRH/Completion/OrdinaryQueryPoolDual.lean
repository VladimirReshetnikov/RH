import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianDualSample
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDualSolver
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolShared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairDefect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramFilled

/-! # A uniform inverse bound for the two-list right table

Compute a dual from the exact coefficient matrix. Evaluate it at a
separate, sufficiently accurate root. The same dual controls the
rank and inverse height on every later observation mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 63000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianGramEstimates (dualDemand dualDenominator framePrice sample_of_dual tolerance)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalRankNullityCriterion renaming rank → matrixRank
open RationalPolynomialDual (approximate)
open RationalPolynomialSystem (solve regular dual_of_rank)
open TerminalCrossDual (bounded_stack cross_distance)
open TerminalEulerQuotient (original)
open TerminalGeneratorFilling (filling)
open TerminalLatticeSample (tableAt)
open TerminalLatticeSource (integers radius)
open TerminalReferenceGram (reference_shape)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (y : PoolSide) (d : TraceData 1) (F r : PTm 1)

/-- A rational rank test independent of the embedding and the grid. -/
def regularBlock :=
  let g := fixedField y y d F r
  regular F d.degree g.right g.entryDegree g.rowCount g.columnCount

def dualTable :=
  let g := fixedField y y d F r
  solve F d.degree g.right g.entryDegree g.rowCount g.columnCount

def dualHeight :=
  let g := fixedField y y d F r
  RationalPolynomialTableRadius.radius (y.dualTable d F r) g.entryDegree g.rowCount g.columnCount
    (radius F d.degree)

def reading (μ i : PTm 1) :=
  let t := sampleTrace y y d F r μ
  tableAt t r t.original i

variable (K : PTm 1)

def dualResolution :=
  dualDemand (d.rows*d.classes) d.columns (y.dualHeight d F r) (y.sharedError d F K)

def dualGrid := y.sharedGrid d F (y.dualResolution d F r K)

def inverseBound :=
  let b := d.rows*d.classes
  framePrice b d.columns (y.sharedCap d F K) (dualDenominator b d.columns (y.dualHeight d F r))

theorem rank_and_height (u i : PTm 1) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hm : le one d.degree ∈ theory M z) (int : integers F d.degree ∈ theory M z)
    (rank : TerminalEulerRank.test F d.degree ∈ theory M z)
    (hb : le one d.rows ∈ theory M z) (hc : le one d.classes ∈ theory M z)
    (hs : le one d.support ∈ theory M z) (hr : le r d.columns ∈ theory M z)
    (hf : filling d.filling d.rows d.coordinates K ∈ theory M z)
    (hi : lt i d.degree ∈ theory M z) (reg : y.regularBlock d F r ∈ theory M z)
    (hu : le (y.dualGrid d F r K) u ∈ theory M z) :
    let Y := y.reading d F r u i
    let b := d.rows*d.classes
    (matrixRank Y b d.columns ≐ d.columns) ∈ theory M z ∧
      le (TerminalReferenceGram.height Y b d.columns) (y.inverseBound d F r K) ∈ theory M z := by
  intro Y b
  let g := fixedField y y d F r
  let P := y.dualTable d F r
  let D := two*tolerance d.columns
  let E := RationalPolynomialDual.demand (original F d.degree) d.degree P g.right g.entryDegree
    b d.columns (radius F d.degree) D
  let R := y.dualResolution d F r K
  let v := R + E
  have read := y.shared_reading d F r K u v i R gen hx hm int rank hb hs hr hf hi
    (of_derivation .nil (Common.one_le_succ _)) hu (of_derivation .nil (le_add_right _ _))
  have hd : le one D ∈ theory M z :=
    of_derivation .nil (Common.one_le_mul _ _ Common.one_le_two (Common.one_le_succ _))
  apply mem_and_iff.mp
  ipra_derive [hm,rank,hb,hc,hi,reg,read,hd]
  have he := RationalPolynomialDual.demand_positive (original F d.degree) d.degree P g.right
    g.entryDegree b d.columns (radius F d.degree) hd
  have hz := TerminalLatticeSample.Pairing.root_bounds F d.degree v i E hi rank he (le_add_left _ _)
  have test := dual_of_rank hm reg
  have dual := approximate hm (monic_length _ _ _) (monic_head _ _ _) test hz.andE₁ hd hz.andE₂
  exact sample_of_dual (Common.one_le_mul _ _ hb hc)
    (reference_shape _ _ _ _ _ _ _ _ _ _ _) (bounded_stack P g.entryDegree b d.columns hz.andE₁)
    (cross_distance dual) (le_refl R) read

#print axioms rank_and_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
