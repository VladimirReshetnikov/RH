import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinDomination

/-! Approximate the entire window by the quadratures at a common
spectral point. The discrepancy is scaled by the mesh width before
summing. All parameters are free terms, including the grid datum. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinNamed

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open RHContourMellinDomination (weights)
open RHContourMellinExplicit (report named named_at exact_report)
open RHContourMellinGrid (ready point_distance)
open RHContourMellinWindow (value body rowData data row_at)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (t u B : PTm 1) (μ : PTm 2)

theorem report_distance (N x d M L m p C E K κ f W y r0 z : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d M L m)
    (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) (ht : Γ ⊢[PRAAx] le m (scalarAt t x))
    (hz : Γ ⊢[PRAAx] bounded (qsub r0 z) M one)
    (arg : Γ ⊢[PRAAx] coefficient (shifted (scalarAt u x) (scalarAt B x)) (scalarAt B x) ≐ qsub r0 z)
    (hw : Γ ⊢[PRAAx] weights g μ N x p C E K κ f W y) :
    Γ ⊢[PRAAx] distanceBounded (value g N d x p C E K κ f r0 z)
      (report g t u B N x p C E K κ f) (N*(W*num 5)) (nodeDen g x*unit m) := by
  refine distance_congr (.eqRefl _) (exact_report g t u B N x p C E K κ f) (.eqRefl _) (.eqRefl _) ?_
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  unfold value
  ipra_qsum_dist (W*num 5) (nodeDen g x*unit m) [hi] with [grid,hB,ht,hz,arg,hw,hb] using [subst_scalarAt]
  ipra_scope i sh Δ shifting [N,x,d,M,L,m,p,C,E,K,κ,f,W,y,r0,z]
  ipra_specialize hw at i as w with [hi] using [weights]
  have h := point_distance g N' i x' d' M' L' m' _ _ _ _ grid hi hB ht hz arg
  exact distance_congr (row_at g i d' x' p' C' E' K' κ' f' r0' z').eqSymm
    (named_at g t u B i x' p' C' E' K' κ' f').eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left hb (unit_positive m') w.andE₂ h)

#print axioms report_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinNamed
