import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryFactors

/-! # Auxiliary columns verified before sampling

The checks involve only the polynomial dictionary, the addresses and
the marked coefficients. They imply the short-column test at every
mesh on both sides, with no condition on the coefficient search height. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrincipalSlots (groupSize)
open RationalConstantEvaluation (constantRow)
open RationalGaussianEmbedding (scalarZero)
open SpreadColumnBasis (coefficients generators width integral_cells)
open TerminalGeneratorReference (referenceClasses)
open TerminalLatticeSample (direct_sample polynomial)
open TerminalLiftBranchCost (pairedTarget slots generatorBlocks)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (q : Request)

namespace PoolSide

variable (y : PoolSide) (d : TraceData 1) (r : PTm 1)

def constantCodes (M : PRAModel) (z : M.V) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := pairedTarget S cutoffCoordinate t
  let n := slots S cutoffCoordinate t
  let G := groupSize (var 0)
  ∀ h j, lt h d.classes ∈ theory M z → lt j d.columns ∈ theory M z → le r j ∈ theory M z →
    ∃ (p : PTm 1) (f : PTm 2) (u : PTm 1), lt p (width D n) ∈ theory M z ∧
      let read := fun τ l v =>
        (polynomial y.values (cell (fstT (cell y.responses h j)) τ l) ≐ constantRow v d.degree) ∈ theory M z
      ∀ τ, lt τ G ∈ theory M z →
        ((inst2 f τ u ≐ qzero) ∈ theory M z ∧ ∀ l, lt l d.coordinates ∈ theory M z → read τ l scalarZero) ∨
        ((inst2 f τ u ≐ markedScalar (var 0) τ) ∈ theory M z ∧ ∀ l, lt l d.coordinates ∈ theory M z →
          read τ l (cell (generators D n) l p))

theorem generators_of_codes (F μ i : PTm 1) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hi : lt i d.degree ∈ theory M z)
    (dim : d.coordinates = TerminalReferenceGram.count
      (pairedTarget q.movingInputs cutoffCoordinate (movingOrder q.tailOrder))
      (slots q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)))
    (codes : y.constantCodes q d r M z) :
    let G := groupSize (var 0)
    let P := (y.table d r F μ).packets (var 0) d r
    let X := referenceClasses P d.degree i d.classes d.coordinates d.columns G d.support r
    generatorBlocks q.movingInputs (movingOrder q.tailOrder) M z X d.classes d.columns r G := by
  intro G P X h j hh hj ha
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := pairedTarget S cutoffCoordinate t
  let n := slots S cutoffCoordinate t
  obtain ⟨p,f,u,hp,select⟩ := codes h j hh hj ha
  have integral : RationalIntegerTable.integralCells (coefficients D n) d.coordinates (width D n) ∈ theory M z := by
    rw [dim]
    exact of_derivation .nil (integral_cells D n)
  refine ⟨p,GaussianRationalFiniteSum.sum f G u,hp,?_⟩
  rw [← dim]
  refine (y.table d r F μ).auxiliary_class_factor d F μ h j gen hx hh hj ha hi integral hp ?_
  intro τ ht
  have sample (l v : PTm 1) (hl : lt l d.coordinates ∈ theory M z)
      (code : (polynomial y.values (cell (fstT (cell y.responses h j)) τ l) ≐ constantRow v d.degree) ∈
        theory M z) := ipra_fact [hh,hj,ha,ht,hl,code] => direct_sample F d.degree y.values μ
          y.responses d.classes d.coordinates d.columns G d.support r h j τ l _ hh hj ha ht hl code
  rcases select τ ht with ⟨e,off⟩ | ⟨e,on⟩
  · exact .inl ⟨e,fun l hl => sample l _ hl (off l hl)⟩
  · refine .inr ⟨e,fun l hl => sample l _ hl ?_⟩
    rw [dim]
    exact on l hl

end PoolSide

theorem PoolPlan.short_of_constants (a : PoolPlan) (b : PTm 1)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (left : a.left.constantCodes q (a.rows q b) (a.rank q b) M z)
    (right : a.right.constantCodes q (a.rows q b) (a.rank q b) M z) :
    a.shortTests q b M z := by
  apply a.short_of_generators q b gen hx hN guard
  intro e t
  let μ := a.mesh q b e t
  exact ⟨fun i hi => a.left.generators_of_codes q _ _ a.polynomial μ i gen hx hi rfl left,
    fun i hi => a.right.generators_of_codes q _ _ a.polynomial μ i gen hx hi rfl right⟩

#print axioms PoolSide.generators_of_codes
#print axioms PoolPlan.short_of_constants

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
