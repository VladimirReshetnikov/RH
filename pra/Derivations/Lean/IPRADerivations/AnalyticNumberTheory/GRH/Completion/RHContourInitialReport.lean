import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialShares
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicit

/-! The two grids need only have the same physical nodes. In particular,
the real logarithm and kernel clocks and the prime-transform clocks
can be chosen separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialReport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open RHContourInitialNodes (evaluation row_at perturbation)
open RHContourInitialProduct (cost product)
open RHContourInitialSplit (table)
open RHContourMellinExplicit (report exact_report named_at)
open RHContourMellinGrid (ready)
open RHContourMellinWindow (weightBody weight_at data subst_data subst_nodeDen)
open RHContourRealBound (path)
open RHContourRealIndex (indexed read)
open RHContourRealPath (start)
open RHContourRealShares (rows)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeSum (mellinPower)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g h : Grid) (r u B : PTm 1)

ipra_subst path [subst_scalarAt]

theorem report_at (N x y₀ y d M L m p W C E D K κ f R v : PTm n)
    (route : Γ ⊢[PRAAx] path g x W C E D)
    (same : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y)
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ scalarAt h.offset y)
    (payload : Γ ⊢[PRAAx] scalarAt r x ≐ data y₀ p C E K κ f)
    (fixed : Γ ⊢[PRAAx] RHContourQuery.same h y₀ y)
    (grid : Γ ⊢[PRAAx] ready g N x d M L m)
    (hp : Γ ⊢[PRAAx] le m (scalarAt g.kernelClock x))
    (ht : Γ ⊢[PRAAx] le m (scalarAt h.logClock y))
    (hv : Γ ⊢[PRAAx] bounded (perturbation W E D v) M one)
    (arg : Γ ⊢[PRAAx] coefficient (shifted (scalarAt u y) (scalarAt B y)) (scalarAt B y) ≐
      qadd (perturbation W E D v) (qnegative (radiusPoint (start W) W)))
    (small : Γ ⊢[PRAAx] rows h N y p C E K κ f R) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (table g (indexed (weightBody h) r) d N x) v)
      (report h h.logClock u B N y p C E K κ f) (N*(R*cost M L)) (nodeDen h y*unit m) := by
  refine distance_congr (evaluation _ _ _ _ _ _).eqSymm
    (exact_report h h.logClock u B N y p C E K κ f) (.eqRefl _) (.eqRefl _) ?_
  have hb : Γ ⊢[PRAAx] le one (nodeDen h y) := unit_positive _
  ipra_qsum_dist (R*cost M L) (nodeDen h y*unit m) [hi]
    with [route,same,offset,payload,fixed,grid,hp,ht,hv,arg,hb] using [subst_scalarAt,subst_data,RHContourQuery.subst_same]
  ipra_scope i sh Δ shifting [N,x,y₀,y,d,M,L,m,p,W,C,E,D,K,κ,f,v]
  have bound := small.allOpen.wk.impE hi
  have near := product g N' i x' d' M' L' m' _ _ _ _ _ _ _ grid hi hp ht hv
    (qmul_canonical _ _) route.andE₁ arg
  have first := row_at g (indexed (weightBody h) r) i d' x' v' W' C' E' D' route
  rw [read] at first
  have node : Δ ⊢[PRAAx] nodeNum g i x' ≐ nodeNum h i y' :=
    congrAdd same (congrAdd offset (.eqRefl _))
  have power : Δ ⊢[PRAAx] point (scalarAt h.logClock y') (shifted (scalarAt u y') (scalarAt B y'))
      (scalarAt B y') (nodeNum g i x') (nodeDen g x') ≐ mellinPower h h.logClock u B i y' := by
    unfold mellinPower
    ipra_rw [node,same]
  have e := (congrInst2 (weightBody h) (.eqRefl i) payload).eqTrans
    ((weight_at h i y₀' p' C' E' K' κ' f').eqTrans
      (RHContourQueryRows.weight_eq h y₀' y' i p' C' E' K' κ' f' fixed))
  exact distance_congr (first.eqTrans (qmul_congr e (.eqRefl _))).eqSymm
    (named_at h h.logClock u B i y' p' C' E' K' κ' f').eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left hb (unit_positive _) bound
      (distance_congr (.eqRefl _) power (.eqRefl _) (.eqRefl _) near))

theorem unchanged (y : PTm n) : Γ ⊢[PRAAx] RHContourQuery.same h y y := by
  unfold RHContourQuery.same RHContourQuery.sameSource
  ipra_split! <;> exact .eqRefl _

theorem report_distance (N x y d M L m p W C E D K κ f R v : PTm n)
    (route : Γ ⊢[PRAAx] path g x W C E D)
    (same : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y)
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ scalarAt h.offset y)
    (payload : Γ ⊢[PRAAx] scalarAt r x ≐ data y p C E K κ f)
    (grid : Γ ⊢[PRAAx] ready g N x d M L m)
    (hp : Γ ⊢[PRAAx] le m (scalarAt g.kernelClock x))
    (ht : Γ ⊢[PRAAx] le m (scalarAt h.logClock y))
    (hv : Γ ⊢[PRAAx] bounded (perturbation W E D v) M one)
    (arg : Γ ⊢[PRAAx] coefficient (shifted (scalarAt u y) (scalarAt B y)) (scalarAt B y) ≐
      qadd (perturbation W E D v) (qnegative (radiusPoint (start W) W)))
    (small : Γ ⊢[PRAAx] rows h N y p C E K κ f R) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (table g (indexed (weightBody h) r) d N x) v)
      (report h h.logClock u B N y p C E K κ f) (N*(R*cost M L)) (nodeDen h y*unit m) := by
  exact report_at g h r u B N x y y d M L m p W C E D K κ f R v route same offset payload
    (unchanged h y) grid hp ht hv arg small

#print axioms report_at
#print axioms report_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialReport
