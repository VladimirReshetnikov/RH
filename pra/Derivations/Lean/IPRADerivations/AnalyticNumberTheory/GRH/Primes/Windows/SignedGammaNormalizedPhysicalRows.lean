import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNormalizedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaPhysicalJetRows

/-! Normalize the actual literal samples and the model by the same
exact factor before comparing with the physical polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedPhysicalRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPolynomialForwardDifferenceGrid (point sample_lookup samples)
open GaussianPolynomialForwardDifferenceGridError (rowBound row_at)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open SignedGammaGeometricRowPayment
  (literalRows modelRows modelValue nodeCount subst_modelValue subst_nodeCount)
open SignedGammaNormalizedMoment (scaledRows scaled_row_at)
open SignedGammaPhysicalJetRows (zero_grid_point)
open SignedGammaWindowSelection (Grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normalizedChartRows (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y scale C Q E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (nodeCount grid p)) ⟶
    distanceBounded
      (qmul (Syn.shift scale)
        (modelValue grid H fpos fneg (fstT (Syn.shift p)) (inst2 f (var 0) (Syn.shift y))))
      (evaluate (Syn.shift C) (radiusPoint (var 0) (Syn.shift Q))) (Syn.shift E) (Syn.shift D))

private theorem shift_nodeCount (grid : Grid) (p : PTm n) :
    Syn.shift (nodeCount grid p) = nodeCount grid (Syn.shift p) :=
  subst_nodeCount (fun i => var i.succ) grid p

ipra_subst normalizedChartRows [Syn.subst_shift,Syn.shift_subst,shift_nodeCount,subst_modelValue]

private theorem chart_at (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y scale C Q E D j : PTm n)
    (rows : Γ ⊢[PRAAx] normalizedChartRows grid H fpos fneg f p y scale C Q E D)
    (hj : Γ ⊢[PRAAx] lt j (nodeCount grid p)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul scale (modelValue grid H fpos fneg (fstT p) (inst2 f j y)))
      (evaluate C (radiusPoint j Q)) E D := by
  ipra_elim rows at j with [hj] using [normalizedChartRows]

private theorem model_at (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2) (p y W j : PTm n)
    (model : Γ ⊢[PRAAx] modelRows grid H fpos fneg f p y W)
    (hj : Γ ⊢[PRAAx] lt j (nodeCount grid p)) :
    Γ ⊢[PRAAx] entry W j ≐ modelValue grid H fpos fneg (fstT p) (inst2 f j y) := by
  ipra_elim model at j with [hj] using [modelRows]

/-- Compare the exact normalized literal rows to the local polynomial
at the mesh step 1/Q. When the normalization has norm at most one,
the original literal approximation needs no increase in its error. -/
theorem normalized_literal_rows_against_chart (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2)
    (p y W scale C Q A E D : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hscale : Γ ⊢[PRAAx] bounded scale one one)
    (literal : Γ ⊢[PRAAx] rowBound (literalRows grid H fpos fneg p) W (nodeCount grid p) A D)
    (model : Γ ⊢[PRAAx] modelRows grid H fpos fneg f p y W)
    (chart : Γ ⊢[PRAAx] normalizedChartRows grid H fpos fneg f p y scale C Q E D) :
    Γ ⊢[PRAAx] rowBound (scaledRows (literalRows grid H fpos fneg p) scale (nodeCount grid p))
      (samples C (nodeCount grid p) qzero (radiusPoint one Q)) (nodeCount grid p) (A+E) D := by
  ipra_enter [hj] with [hQ,hD,hscale,literal,model,chart] using [scaledRows]
  let j : PTm (n+1) := var 0
  let p' := Syn.shift p
  let y' := Syn.shift y
  let W' := Syn.shift W
  let C' := Syn.shift C
  let Q' := Syn.shift Q
  let s' := Syn.shift scale
  let D' := Syn.shift D
  let N := nodeCount grid p'
  let L := literalRows grid H fpos fneg p'
  have orig := row_at L W' N (Syn.shift A) D' j literal hj
  have lifted := multiply_distance_bound s' _ _ _ _ hD hscale orig
  have scalar := model_at grid H fpos fneg f p' y' W' j model hj
  have readLeft := scaled_row_at L s' N j hj
  have left := distance_congr readLeft.eqSymm (qmul_congr (.eqRefl _) scalar) (.eqRefl _) (.eqRefl _) lifted
  have cmp := chart_at grid H fpos fneg f p' y' s' C' Q' (Syn.shift E) D' j chart hj
  have atChart := (sample_lookup C' N qzero (radiusPoint one Q') j hj).eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl _) (zero_grid_point Q' j hQ))
  exact distance_triangle_same _ _ _ _ _ _ hD left
    (distance_congr (.eqRefl _) atChart.eqSymm (.eqRefl _) (.eqRefl _) cmp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedPhysicalRows
