import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryWitness

/-! # Exact auxiliary entries in the reference matrix

At every generator label the filled column is the chosen column of
the increasing polynomial table multiplied by one marked class sum
per block. Neither factor uses the mesh or the generator label. -/

set_option autoImplicit false
set_option maxHeartbeats 385000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScaledColumn (scaled rightMap_at)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrincipalSlots (groupSize)
open RationalRowSpanGaussianEmbedding (matrix)
open SourceCoefficientReductionSearch (searchResult)
open SpreadColumnBasis (coefficients width)
open SpreadColumnBasis.Short (increasing expansion)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalGeneratorFilling (filled subst_filled)
open TerminalGeneratorSide (reference)
open TerminalLiftBranchCost (pairedTarget slots targetWidth target_search paired_target_count)
open TerminalReferenceGram (count)
open TerminalSourceShortNorm (stacked_row_at)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request)

def classSum (b k h j : PTm 1) :=
  sum (classMask b (var 0) (u.translations k) h j (entry u.classes j)) (groupSize (var 0)) (var 0)

theorem filled_target {Γ : List (Fm PTm 1)} {D n m X c k h l j p v : PTm 1}
    (e : Γ ⊢[PRAAx] retainedFillingCount D n ≐ m) (search : Γ ⊢[PRAAx] searchResult D n) :
    (Γ ⊢[PRAAx] le one m) → (Γ ⊢[PRAAx] lt h c) → (Γ ⊢[PRAAx] lt l m) →
    (Γ ⊢[PRAAx] lt j k) → (Γ ⊢[PRAAx] lt p (width D n)) →
    (Γ ⊢[PRAAx] scaled (entry X h) (coefficients D n) (count D n) j p v) →
    (Γ ⊢[PRAAx] cell (filled (TerminalReferenceGram.selected D n) X c m (count D n) k) (m*h+l) j ≐
      qmul v (cell (increasing D n) l p)) := by
  intro hm hh hl hj hp hs
  let b := retainedFillingCount D n
  let A := matrix (TerminalReferenceGram.selected D n) b (count D n)
  have hb : Γ ⊢[PRAAx] le one b := le_congr (.eqRefl _) e.eqSymm hm
  have hi : Γ ⊢[PRAAx] lt l b := lt_congr (.eqRefl _) e.eqSymm hl
  ipra_rw [← e] using [subst_cell,subst_filled]
  refine (stacked_row_at A X c b (count D n) k h l j hb hh hi hj).eqTrans
    ((rightMap_at A hs hi hj hp).eqTrans ?_)
  exact (qmul_recode_right _ _).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (expansion D n l p search hi hp)).eqTrans
      (qmul_recode_right _ _))

theorem reference_entry (b r F J μ i h l j : PTm 1) (d : TraceData 1) (y : PoolSide)
    (gen : Generated M z) (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (classes : d.classes = rowCount b (var 0)) (hm : le one d.rows ∈ theory M z)
    (hi : lt i d.degree ∈ theory M z) (hh : lt h d.classes ∈ theory M z)
    (hl : lt l d.rows ∈ theory M z) (hj : lt j d.columns ∈ theory M z) (ha : le r j ∈ theory M z) :
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := pairedTarget S cutoffCoordinate t
    let n := slots S cutoffCoordinate t
    let Y := (u.install q b r d y).withScalar q F J d.degree
    let P := (Y.table d r F μ).packets (var 0) d r
    d.coordinates = count D n → d.rows = targetWidth S cutoffCoordinate t → d.filling = TerminalReferenceGram.selected D n →
    let T := reference d.filling P d.degree i d.classes d.rows d.coordinates d.columns (groupSize (var 0)) d.support r
    (cell T (d.rows*h+l) j ≐ qmul (u.classSum b d.columns h j)
      (cell (increasing D n) l (entry (u.picks q d.columns) j))) ∈ theory M z := by
  intro S t D n Y P dims rows fill T
  let p := entry (u.picks q d.columns) j
  have hp : lt p (width D n) ∈ theory M z := ipra_fact [hj] => u.pick_lt q hj
  have factor := (Y.factor_of_code q d r F μ i h j p _ _ gen hx hi dims hh hj ha hp
    (u.code_at q b r F J d y hx cover classes hh hj ha)).2
  unfold T reference
  rw [dims,rows,fill]
  rw [dims] at factor
  rw [rows] at hm hl
  ipra_derive [hm,hh,hl,hj,hp,factor]
  exact filled_target (paired_target_count S cutoffCoordinate t) (target_search S cutoffCoordinate t)
    hm hh hl hj hp factor

#print axioms filled_target
#print axioms reference_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
