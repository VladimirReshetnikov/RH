import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StartOverlapModel

/-!
# The headed model at the last centre

Notation of `HeadGermAgreement` and `AgreementEndpointCentre`: `T' = T(x)`, `P' = P(x)`,
`d = degreeProgram(T',P',x)` (`lastDegree`), `p = P' ∸ (d+1)` (`lastPrecision`), `W_T` the window
polynomial of the last stage (`lastWindow`), `0` the code `centrePoint` of the last centre. The germ
of the last stage of the headed model is the truncated product of
`F_T = G_T − Hp_T + Hm_T` and `H_T`, with `G_T = G(T',P',x)`, `H_T = H(T',P',x)` and the halves of the
head at the datum `(T',x)`. Write `hd_T = Hp_T(0) − Hm_T(0)` (the value of the germ of the head) and
`Hd_T(0) = hd_T·H_T(0)` (the head with the factor of the model, i.e. the anchored head).

* `headed_centre_agreement`: the two outputs of `AgreementEndpointCentre.agreement_at_centre` for the
  headed program: `|W_T(0) − Q_T(0)| ≤ 2^-p` for the germ value `Q_T(0)` of the headed model, and
  `sign (fstT (W_T(0)))`;
* `headed_value_at`: at a point `|w| ≤ 1`, the value of the truncated product is within
  `d·Af·Ah/2^(d+1)` of `G(w)·H(w) − (Hp(w) − Hm(w))·H(w)` (`AnchorGermProduct.product_tail`,
  `HeadGermFactor.headed_evaluation`);
* `headed_centre`: **`|W_T(0) − (G_T(0)·H_T(0) − Hd_T(0))| ≤ 2^-p + d·Af·Ah/2^(d+1)`** (one fraction
  with the denominator `2^p·2^(d+1)`) and `sign (fstT (W_T(0)))`;
* `centre_zero`: the code of the centre has norm zero;
* `half_centre_bound`: **`|Hp(0)| ≤ N·Wn/Wd`** for a quadrature polynomial over `N` nodes with
  `|w_i| ≤ Wn/Wd` (and any bound of the arguments): the value at the centre is at most the sum of the
  moduli of the weights; `head_centre_bound`: `|hd| ≤ N·(Wp + Wm)/Wd` for the two halves.

How the bound of the head depends on the configuration (not formalized beyond `half_centre_bound`):
for the head of `HeadGermNodes` the node range is `N = b·L` (`b = 2^v` the mesh, `L` the cutoff
floor of the cofinal near bound) and the weights at the stage `T'` are
`ρ±_n·(1/n)·κ_n(σ_T)` with `κ_n ≈ (b/n)^(σ_T) ≤ 1`, so `|hd_T| ≤ Σ_{b ≤ n < b(L+1)} (ρ⁺_n + ρ⁻_n)/n`,
a sum of at most `L` unit blocks of the two parts of the node-source density on `1 ≤ y < L+1`; the
anchored head is that times `|H_T(0)| ≈ 2^(rσ_T − ν)` (`r = ⌈log₂(L+1)⌉ ∸ 1`). The data are those of
the continuation's own configuration (`g`, `s₀`, through `L`, the mesh, the barrier clock, the
uniform centre cap, `ν`) and the node-source density at the cutoffs `k ≤ L+1`; the demand and the
stage enter only through `σ_T` in the kernel.

Not proved here: the hypotheses of `HeadGermAgreement.headed_agreement` (in `headed_centre_agreement`,
`headed_centre`), the lengths and the caps `capFT`, `capHT` of the two factors at the last stage, and
the node bounds `rowsW`, `rowsA` of `half_centre_bound`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPositiveRealArithmetic (sign positive_zero)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate positive_product qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open AnchorGermProduct (truncatedProduct product_tail)
open ModelJoinProduct (productProgram product_program_at)
open AgreementEndpointNode (node_join_final_positive11)
open AgreementEndpointCentre (centrePoint centre_bounded agreement_at_real lastWindow lastPrecision)
open StartOverlapModel (inner_point)
open HeadGermHalf (half_cap_point)
open HeadGermFactor (headedTable headed_length headed_evaluation)
open HeadGermStage (headHalf head_half_at headedFactor headed_factor_at headedPathInputs)
open HeadGermAgreement (headed_agreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree of the last stage. -/
abbrev lastDegree (T P : PTm 1) (x : PTm n) : PTm n :=
  inst3 degreeProgram (scalarAt T x) (scalarAt P x) x

/-! ### The centre -/

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) :=
  le_of_eq_add (d := num 7) (by ipra_ring)

/-- The code of the centre has norm zero. -/
theorem centre_zero : Γ ⊢[PRAAx] bounded (centrePoint : PTm n) zero one :=
  bounded_radius_mono _ (one*zero) (num 8*one) zero one
    (positive_product _ _ eight_positive (le_refl one)) (le_refl one)
    (le_of_eq_add (d := zero) (by ipra_ring))
    (bounded_product _ _ one (num 8) zero one eight_positive (le_refl one)
      (radius_bounded one (num 8) eight_positive) MetricTactics.bounded_qzero)

/-- The code of the centre lies in the unit disk. -/
theorem centre_unit : Γ ⊢[PRAAx] bounded (centrePoint : PTm n) one one :=
  bounded_radius_mono _ one (num 8) one one eight_positive (le_refl one)
    (le_of_eq_add (d := num 7) (by ipra_ring)) (inner_point qzero centre_bounded)

/-! ### The head at the centre -/

/-- **The value at the centre of a quadrature polynomial is at most the sum of the moduli of its
weights**: `|F(0)| ≤ N·Wn/Wd` if `|w_i| ≤ Wn/Wd` on the node range (`A`: any bound of the
arguments). -/
theorem half_centre_bound (weight argument : PTm 2) (N d y A Wn Wd : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsW : Γ ⊢[PRAAx] summandsBounded weight N y Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded argument N y A one) :
    Γ ⊢[PRAAx] bounded (evaluate (buffer weight argument d N y) centrePoint) (N*Wn) Wd :=
  bound_congr (.eqRefl _)
    (congrMul (.eqRefl N)
      ((congrMul (.eqRefl Wn) ((congrAp2 powF (zero_mul A) (.eqRefl (num 3))).eqTrans (pw_zero (num 3)))).eqTrans
        (Common.mul_one_right Wn)))
    (.eqRefl _)
    (half_cap_point weight argument N d y centrePoint zero A Wn Wd hWd rowsW rowsA centre_zero)

/-- **The value of the germ of the head at the centre**: `|Hp(0) − Hm(0)| ≤ N·(Wp + Wm)/Wd`. -/
theorem head_centre_bound (wp ap wm am : PTm 2) (N d y A Wp Wm Wd : PTm n)
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (rowsP : Γ ⊢[PRAAx] summandsBounded wp N y Wp Wd)
    (rowsAp : Γ ⊢[PRAAx] summandsBounded ap N y A one)
    (rowsM : Γ ⊢[PRAAx] summandsBounded wm N y Wm Wd)
    (rowsAm : Γ ⊢[PRAAx] summandsBounded am N y A one) :
    Γ ⊢[PRAAx] bounded
      (qsub (evaluate (buffer wp ap d N y) centrePoint) (evaluate (buffer wm am d N y) centrePoint))
      (N*Wp+N*Wm) Wd :=
  MetricTactics.bounded_difference_same hWd (half_centre_bound wp ap N d y A Wp Wd hWd rowsP rowsAp)
    (half_centre_bound wm am N d y A Wm Wd hWd rowsM rowsAm)

/-! ### The value of the headed product -/

private theorem distribute (g h k : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub g h) k ≐ qsub (qmul g k) (qmul h k) := by ipra_gauss_eq

/-- **The truncated product `(G − Hp + Hm)·H` at a point of the unit disk**: within
`d·Af·Ah/2^(d+1)` of `G(w)·H(w) − (Hp(w) − Hm(w))·H(w)`. -/
theorem headed_value_at (G Hp Hm H d w R Af Ah : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hHp : Γ ⊢[PRAAx] length Hp ≐ succ d)
    (hHm : Γ ⊢[PRAAx] length Hm ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capF : Γ ⊢[PRAAx] diskCap (headedTable G Hp Hm d) R one Af one)
    (capH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (truncatedProduct (headedTable G Hp Hm d) H d d d) w)
      (qsub (qmul (evaluate G w) (evaluate H w))
        (qmul (qsub (evaluate Hp w) (evaluate Hm w)) (evaluate H w)))
      (monus (d+d) d*(Af*Ah)) ((one*one)*unit (succ d)) :=
  distance_symmetric _ _ _ _
    (positive_product _ _ (positive_product _ _ (le_refl one) (le_refl one)) (unit_positive (succ d)))
    (distance_congr
      ((qmul_congr (headed_evaluation G Hp Hm d w hG hHp hHm) (.eqRefl _)).eqTrans (distribute _ _ _))
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (product_tail (headedTable G Hp Hm d) H d d d w one R Af Ah one one (headed_length _ _ _ _) hH
        (le_add_right d d) (le_refl one) (le_refl one) (le_refl one) hR capF capH hw))

/-! ### The last centre of the continuation -/

/-- **The headed model at the last centre**: the window value `W_T(0)` is within `2^-(P(x) ∸ (d+1))`
of the germ value of the headed model, and its real part is nonnegative. -/
theorem headed_centre_agreement (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (x Ag Ap Am A Ah b : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs G wp ap wm am Nh H (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable (inst3 G (succ zero) (nodeStageOne g c T P x) x)
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 H (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    Γ ⊢[PRAAx]
      distanceBounded (evaluate (lastWindow g s₀ c T P x) centrePoint)
        (evaluate (inst3 (productProgram (headedFactor G (headHalf wp ap Nh) (headHalf wm am Nh)) H)
          (scalarAt T x) (scalarAt P x) x) centrePoint)
        one (unit (lastPrecision T P x)) ⋏
      sign (fstT (evaluate (lastWindow g s₀ c T P x) centrePoint)) :=
  let pos := node_join_final_positive11 g s₀ M c T P x srcF srcG clock unitAtNodes scalar hv
  let both := agreement_at_real _ _ _ _ _ _ _ qzero
    (headed_agreement g s₀ M c T P G wp ap wm am Nh H x Ag Ap Am A Ah b srcF srcG clock unitAtNodes scalar hA
      path overlap hu hv hw final room hT margin hc1)
    pos.andE₁ pos.andE₂ positive_zero centre_bounded
  .andI both.andE₁ both.andE₂.andE₂

/-- **The window value at the last centre against the model value minus the anchored head**:
`|W_T(0) − (G_T(0)·H_T(0) − (Hp_T(0) − Hm_T(0))·H_T(0))| ≤ 2^-p + d·Af·Ah/2^(d+1)`, and
`sign (fstT (W_T(0)))`. -/
theorem headed_centre (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G : PTm 3)
    (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3) (x Ag Ap Am A Ah b R Af AhT : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedPathInputs G wp ap wm am Nh H (constantCap c) (contSlack g c) Ag Ap Am A Ah b
      (scalarAt T x) (scalarAt P x) x)
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable (inst3 G (succ zero) (nodeStageOne g c T P x) x)
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 H (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    -- the two factors at the last stage
    (hGT : Γ ⊢[PRAAx] length (inst3 G (scalarAt T x) (scalarAt P x) x) ≐ succ (lastDegree T P x))
    (hHT : Γ ⊢[PRAAx] length (inst3 H (scalarAt T x) (scalarAt P x) x) ≐ succ (lastDegree T P x))
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capFT : Γ ⊢[PRAAx] diskCap
      (headedTable (inst3 G (scalarAt T x) (scalarAt P x) x)
        (buffer wp ap (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x))
        (buffer wm am (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x)) (lastDegree T P x))
      R one Af one)
    (capHT : Γ ⊢[PRAAx] diskCap (inst3 H (scalarAt T x) (scalarAt P x) x) R one AhT one) :
    Γ ⊢[PRAAx]
      distanceBounded (evaluate (lastWindow g s₀ c T P x) centrePoint)
        (qsub
          (qmul (evaluate (inst3 G (scalarAt T x) (scalarAt P x) x) centrePoint)
            (evaluate (inst3 H (scalarAt T x) (scalarAt P x) x) centrePoint))
          (qmul
            (qsub
              (evaluate (buffer wp ap (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x)) centrePoint)
              (evaluate (buffer wm am (lastDegree T P x) (inst1 Nh x) (pairT (scalarAt T x) x)) centrePoint))
            (evaluate (inst3 H (scalarAt T x) (scalarAt P x) x) centrePoint)))
        (one*((one*one)*unit (succ (lastDegree T P x)))+
          monus (lastDegree T P x+lastDegree T P x) (lastDegree T P x)*(Af*AhT)*unit (lastPrecision T P x))
        (unit (lastPrecision T P x)*((one*one)*unit (succ (lastDegree T P x)))) ⋏
      sign (fstT (evaluate (lastWindow g s₀ c T P x) centrePoint)) := by
  have ag := headed_centre_agreement g s₀ M c T P G wp ap wm am Nh H x Ag Ap Am A Ah b srcF srcG clock
    unitAtNodes scalar hA path overlap hu hv hw final room hT margin hc1
  have ag1 := ag.andE₁
  rw [product_program_at, headed_factor_at, head_half_at, head_half_at] at ag1
  exact .andI
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ (unit_positive _)
      (positive_product _ _ (positive_product _ _ (le_refl one) (le_refl one)) (unit_positive _)) ag1
      (headed_value_at _ _ _ _ _ centrePoint R Af AhT hGT
        (PrimeRemainderLaplaceCoefficientBuffer.buffer_length _ _ _ _ _)
        (PrimeRemainderLaplaceCoefficientBuffer.buffer_length _ _ _ _ _) hHT hR capFT capHT centre_unit))
    ag.andE₂

#print axioms half_centre_bound
#print axioms head_centre_bound
#print axioms headed_value_at
#print axioms headed_centre_agreement
#print axioms headed_centre

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermCentre
