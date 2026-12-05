import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeNormalizedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPhysicalEntryFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealPolynomial

/-! Read the original finite-difference samples at their literal
rational bases and compare directly against the projected chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeLiteralRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CenteredGeometricPrimeMoment (Data harmonicSlope)
open CenteredGeometricPrimeModelGuard (scaledNormalizer)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GammaEulerMesh (factorial_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaRealValues (projection)
open GaussianPolynomialForwardDifferenceGrid (sample_lookup samples)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open PrimeRemainderRationalPhysicalEntryFold (physicalNumerator physicalDenominator)
open PrimeRemainderRealPolynomial (coefficients evaluate_at_real_vertex)
open SignedGammaComputedMesh (meshPairAt mesh_pair_at_input precision)
open SignedGammaGeometricPowerSeries (nodeBase signed_node_as_power_series)
open SignedGammaGeometricRowPayment (literalRows modelValue nodeCount subst_modelValue subst_nodeCount)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaNamedExponentialRate (cutoff)
open SignedGammaNormalizedMoment (scaledRows scaled_row_at)
open SignedGammaPhysicalJetRows (zero_grid_point)
open SignedGammaRationalMeshBase (literal_node_ratio)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def literalModel (data : Data) (p j : PTm n) : PTm n :=
  modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) (fstT p) (nodeBase data.grid p j)

ipra_subst literalModel [subst_modelValue]

def projectedLiteralRows (data : Data) (p scale C Q E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (nodeCount data.grid p)) ⟶
    distanceBounded (qmul (Syn.shift scale) (literalModel data (Syn.shift p) (var 0)))
      (projection (evaluate (Syn.shift C) (radiusPoint (var 0) (Syn.shift Q)))) (Syn.shift E) (Syn.shift D))

private theorem shift_nodeCount (grid : Grid) (p : PTm n) :
    Syn.shift (nodeCount grid p) = nodeCount grid (Syn.shift p) :=
  subst_nodeCount (fun i => var i.succ) grid p

ipra_subst projectedLiteralRows [Syn.subst_shift,Syn.shift_subst,shift_nodeCount]

private theorem projected_literal_at (data : Data) (p scale C Q E D j : PTm n)
    (rows : Γ ⊢[PRAAx] projectedLiteralRows data p scale C Q E D)
    (hj : Γ ⊢[PRAAx] lt j (nodeCount data.grid p)) :
    Γ ⊢[PRAAx] distanceBounded (qmul scale (literalModel data p j))
      (projection (evaluate C (radiusPoint j Q))) E D := by
  ipra_elim rows at j with [hj] using [projectedLiteralRows]

/-- The projected estimate on the exact model gives a comparison of
the original scaled sample buffer, with the same error numerator. -/
theorem literal_rows_against_projected_chart (data : Data) (p scale C Q E D : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (rows : Γ ⊢[PRAAx] projectedLiteralRows data p scale C Q E D) :
    let grid := data.grid
    let L := nodeCount grid p
    Γ ⊢[PRAAx] rowBound
      (scaledRows (literalRows grid data.horizon (sourcePos data) (sourceNeg data) p) scale L)
      (samples (coefficients C) L qzero (radiusPoint one Q)) L E D := by
  intro grid L
  ipra_enter [hj] with [hQ,rows] using [L, grid, scaledRows]
  let j : PTm (n+1) := var 0
  let p' := Syn.shift p
  let scale' := Syn.shift scale
  let C' := Syn.shift C
  let Q' := Syn.shift Q
  let L' := nodeCount grid p'
  let literal := literalRows grid data.horizon (sourcePos data) (sourceNeg data) p'
  have sample : _ ⊢[PRAAx] entry literal j ≐ literalModel data p' j :=
    signed_node_as_power_series grid data.horizon (sourcePos data) (sourceNeg data) p' j hj
  have left := (scaled_row_at literal scale' L' j hj).eqTrans (qmul_congr (.eqRefl scale') sample)
  have right := (sample_lookup (coefficients C') L' qzero (radiusPoint one Q') j hj).eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl _) (zero_grid_point Q' j hQ))
  have cmp := projected_literal_at data p' scale' C' Q' (Syn.shift E) (Syn.shift D) j rows hj
  exact distance_congr left.eqSymm ((evaluate_at_real_vertex C' j Q' hQ).eqTrans right.eqSymm)
    (.eqRefl _) (.eqRefl _) cmp

/-- The exact ratio at the mesh pair used by the normalized moment also
reads the model of that same literal finite-difference sample. -/
theorem literal_model_at_ratio (data : Data) (x Q l j : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one Q) :
    let grid := data.grid
    let H := data.horizon
    let f := sourcePos data
    let g := sourceNeg data
    let S := scalarAt grid.denominator x
    let r := precision grid H f g x Q
    let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
    let p := meshPairAt grid H f g x Q l
    let U := physicalNumerator grid x Q l L r j
    let V := physicalDenominator grid x Q l L r j
    Γ ⊢[PRAAx] le one V ⋏ lt U V ⋏
      literalModel data p j ≐ modelValue grid H f g x (radiusPoint U V) := by
  intro grid H f g S r L p U V
  let a := scalarAt grid.scale x
  let N := succ (scalarAt grid.order x)
  let A := harmonicSlope a S (mesh l) L
  let k := cutoff A (clock S a Q N r+powerClock A N r)
  have ratio := literal_node_ratio grid x A (fact L) Q k j hS (factorial_positive L) hQ
  have size : Γ ⊢[PRAAx] lt U V := ratio.andE₂.andE₁
  have pos : Γ ⊢[PRAAx] le one V := le_trans ratio.andE₁ (le_of_lt size)
  have readX := mesh_pair_at_input (Γ := Γ) grid H f g x Q l
  have readZ : Γ ⊢[PRAAx] nodeBase grid p j ≐ radiusPoint U V := ratio.andE₂.andE₂
  refine .andI pos (.andI size ?_)
  change Γ ⊢[PRAAx] modelValue grid H f g (fstT p) (nodeBase grid p j) ≐ _
  ipra_congr (modelValue grid H f g (var 0) (var 1) : PTm 2) with [readX,readZ]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeLiteralRows
