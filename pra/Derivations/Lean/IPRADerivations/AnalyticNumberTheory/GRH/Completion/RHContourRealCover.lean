import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinDomination
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinSlacks
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDirichletPrefix

/-! The real and complex calculations may use different sources and
different logarithm clocks. Their node locations must agree. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCover

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleFamily (baseDoublings)
open ActualScheduleWindow (floorAt window_at)
open BlockCoverFloor (window_stage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open KernelExpWeights (sample_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourEnvelope (covers size)
open RHContourMellinGrid (ready)
open RHContourMellinSlacks (slacks weights_of_slacks)
open RHContourMellinWindow (polynomial realSum scaled_at subst_nodeDen subst_scaleData)
open RHContourRealBound (path windows disks mass)
open RHContourRealClocks (clocks largest)
open RHContourRealPath (steps)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g h : Grid)

/-- At precision at least L, the final window includes the panels
up to the dyadic cutoff 2^L. -/
theorem contains (c : PTm 1) (T P L x y : PTm n)
    (mesh : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y)
    (hu : Γ ⊢[PRAAx] scalarAt h.shiftNumerator y ≐ one)
    (hv : Γ ⊢[PRAAx] le one (scalarAt h.shiftDenominator y))
    (hl : Γ ⊢[PRAAx] le L P) :
    Γ ⊢[PRAAx] le (panels g (pw (unit L) one) x) (inst3 (windows h c) T P y) := by
  let cap := ChartRecentringGuard.constantCap c
  let A := floorAt cap T P y
  have lo : Γ ⊢[PRAAx] le L A := le_trans hl (le_add_left _ _)
  have count : Γ ⊢[PRAAx] le L (baseDoublings h A y) := by
    unfold baseDoublings
    ipra_rw [hu,pred_succ]
    refine le_trans (Division.le_quo_of_mul_le (.eqRefl _) ?_) (le_add_left _ _)
    ipra_le! with [lo,mul_le_mul_left A hv]
  have scale : Γ ⊢[PRAAx] le (unit L) (pw two (baseDoublings h A y)) := by
    unfold unit
    ipra_pow_le with [count]
  have less := le_of_lt (Common.pred_lt (Common.pos_of_one_le (unit_positive (Γ := Γ) L)))
  unfold windows
  rw [window_at]
  exact le_congr (congrMul (congrPred (Common.pw_one _)).eqSymm mesh.eqSymm)
    (window_stage h A y).eqSymm (mul_le_mul_right _ (le_trans less scale))

theorem same_sum (μ : PTm 2) (M x p C E y : PTm n)
    (mesh : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ scalarAt h.offset y)
    (clock : Γ ⊢[PRAAx] p ≐ scalarAt h.kernelClock y) :
    Γ ⊢[PRAAx] realSum g μ M x p C E y ≐ realSum h μ M y (scalarAt h.kernelClock y) C E y := by
  unfold realSum
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hi] with [mesh,off,clock] using [subst_nodeDen,subst_scalarAt,subst_scaleData]
  ipra_scope i sh Δ shifting [x,p,C,E,y]
  have num : Δ ⊢[PRAAx] nodeNum g i x' ≐ nodeNum h i y' :=
    congrAdd mesh (congrAdd off (.eqRefl _))
  exact (scaled_at g μ i x' p' C' E' y').eqTrans
    ((qmul_congr (.eqRefl _) (sample_congr clock num mesh (.eqRefl _) (.eqRefl _))).eqTrans
      (scaled_at h μ i y' _ C' E' y').eqSymm)

theorem contour (μ : PTm 2) (c : PTm 1) (G : PTm 3) (J H x y d L m p C E K κ f R W D P A : PTm n)
    (route : Γ ⊢[PRAAx] path h y W C E D)
    (mesh : Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen h y)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ scalarAt h.offset y)
    (clock : Γ ⊢[PRAAx] p ≐ scalarAt h.kernelClock y)
    (hl : Γ ⊢[PRAAx] le L P) (hp : Γ ⊢[PRAAx] le m p) :
    let T := steps W C E D
    let N := panels g (pw (unit L) one) x
    (Γ ⊢[PRAAx] clocks h c T P y) →
    (Γ ⊢[PRAAx] positiveTerms μ (largest h c T P y) y) →
    (Γ ⊢[PRAAx] disks h μ c G T P y A) →
    (Γ ⊢[PRAAx] ready g N x d (size J H) L m) →
    (Γ ⊢[PRAAx] slacks g μ N x p C E K κ f R y) →
    (Γ ⊢[PRAAx] le (N*(R*num 11)) (nodeDen g x*unit m)) →
    (Γ ⊢[PRAAx] covers J C E H (polynomial g d N x p C E K κ f (chartOrigin J)) (two*(one+A)+one)) := by
  intro T N budget pos germs grid signs paid
  have hr := route
  unfold path at hr
  ipra_rcases hr as ⟨_,hE,_,_,_,_,hu,_⟩
  have hv := budget.andE₁.andE₂.andE₂.andE₁
  have enough := contains g h c T P L x y mesh hu hv hl
  have real := mass h μ c G N y W C E D P A route budget pos germs enough
  exact RHContourMellinDomination.contour g μ J H N x d L m p C E K κ f R y _ grid hp hE
    (weights_of_slacks _ _ _ _ _ _ _ _ _ _ _ _ signs) paid
    (bound_congr (same_sum g h μ N x p C E y mesh off clock).eqSymm (.eqRefl _) (.eqRefl _) real)

#print axioms contains
#print axioms same_sum
#print axioms contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCover
