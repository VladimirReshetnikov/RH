import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierIntegerMesh
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierCofinalOddTransform

/-! The odd first-moment transform on one cofinal integer-frequency mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddIntegerMesh

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianCompactRiemannName (mesh_positive)
open GaussianFourierCofinalTransform (gridWithRatioPanels initialReference)
open GaussianFourierFrequencyCancellation (observation_cancel point_cancel weight_cancel)
open GaussianFourierCofinalOddTransform (oddGaussian cofinal_odd_transform_ratio)
open GaussianFourierGridTelescope (grid_at subst_gridData)
open GaussianFourierIntegerMesh (enlargedGridWithRatio)
open GaussianFourierMomentGrid (firstMoment first_at)
open GaussianFourierPhasePoint (point subst_point)
open GaussianRationalRiemannRefinement (leftSum)
open GaussianFourierFrequencyRecurrence (moment)
open GaussianFourierGaussianRecurrence (gaussian subst_gaussian)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem first_moment_cancel (negative : Bool) (p R k b a C E N c d F : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] firstMoment negative p R (k*F) (b*F) a C E N c d ≐ firstMoment negative p R k b a C E N c d := by
  unfold firstMoment leftSum
  apply qmul_congr (.eqRefl _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hb, hE, hN, hF] using [subst_gridData]
  ipra_scope i sh Δ
  let A := sh a*sh N+sh C*i
  let B := sh E*sh N
  have left := (first_at (Γ := Δ) negative i (sh p) (sh R) (sh k*sh F) (sh b*sh F)
    (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)).eqTrans
    (qmul_congr (.eqRefl _) (grid_at false negative i (sh p) (sh R) (sh k*sh F) (sh b*sh F)
      (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)))
  have right := (first_at (Γ := Δ) negative i (sh p) (sh R) (sh k) (sh b) (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)).eqTrans
    (qmul_congr (.eqRefl _) (grid_at false negative i (sh p) (sh R) (sh k) (sh b)
      (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)))
  exact left.eqTrans ((qmul_congr (.eqRefl _) (observation_cancel negative (sh p) (sh R) (sh k) (sh b) A B (sh c) (sh d)
    (sh F) hb (positive_product _ _ hE hN) hF)).eqTrans right.eqSymm)

private theorem moment_cancel (p R k b a C E N c d F : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] moment p R (k*F) (b*F) a C E N c d ≐ moment p R k b a C E N c d :=
  qsub_congr (first_moment_cancel false p R k b a C E N c d F hb hE hN hF)
    (first_moment_cancel true p R k b a C E N c d F hb hE hN hF)

/-- The same spatial panels and observation clock certify every
frequency `j*e/b` with `j ≤ J`, including zero. -/
theorem enlarged_odd_integer_mesh_transform_ratio (adjust : PTm n → PTm n) (B t J j e b c d : PTm n)
    (hGrow : Γ ⊢[PRAAx] le (gridWithRatioPanels id B t (J*e) b c d).frequencyPanels
      (adjust (gridWithRatioPanels id B t (J*e) b c d).frequencyPanels))
    (cap : Γ ⊢[PRAAx] le (J*e) (B*b)) (hJ : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le j J) (he : Γ ⊢[PRAAx] le one e)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := enlargedGridWithRatio adjust B t J e b c d
    Γ ⊢[PRAAx] distanceBounded
      (moment g.clock g.phaseRadius (e*j) b one g.width g.spatialDenominator g.spatialPanels c d)
      (oddGaussian g.clock (e*j) b c d (initialReference g.cutoff c d)) (d+(d*B)*num 3) ((two*c)*unit t) := by
  intro g
  let base := (gridWithRatioPanels id B t (J*e) b c d).frequencyPanels
  let F := g.frequencyPanels
  let A := adjust base
  let i := j*A
  let p := g.clock
  let R := g.phaseRadius
  let C := g.width
  let E := g.spatialDenominator
  let N := g.spatialPanels
  let Z := initialReference g.cutoff c d
  let k := e*j
  have heJ := positive_product (Γ := Γ) J e hJ he
  have grow : Γ ⊢[PRAAx] le base F :=
    le_trans hGrow (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A hJ))
  have hi : Γ ⊢[PRAAx] le i F := mul_le_mul_right A hj
  have basePos : Γ ⊢[PRAAx] le one base :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
  have hF : Γ ⊢[PRAAx] le one F := le_trans basePos grow
  have hE : Γ ⊢[PRAAx] le one E := GaussianGammaIntegralCutoffs.eta_den_positive _ _ _
  have hN : Γ ⊢[PRAAx] le one N := positive_product g.refinement
    (GaussianEvenMomentWholeLine.count g.cutoff zero c d) (le_add_right _ _) (mesh_positive _ _ _)
  have h4 : Γ ⊢[PRAAx] le one (num 4*c) := positive_product _ _ (by ipra_le 3) hc
  have coeff : Γ ⊢[PRAAx] (J*e)*i ≐ k*F := by
    change Γ ⊢[PRAAx] (J*e)*(j*A) ≐ (e*j)*(J*A)
    ipra_ring
  have momentEq : Γ ⊢[PRAAx] moment p R ((J*e)*i) (b*F) one C E N c d ≐ moment p R (k*F) (b*F) one C E N c d := by
    ipra_congr (moment (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl p, .eqRefl R, coeff, .eqRefl (b*F), .eqRefl one, .eqRefl C, .eqRefl E, .eqRefl N,
        .eqRefl c, .eqRefl d] using [moment, firstMoment, leftSum, subst_gridData,
          GaussianRationalRiemannRefinement.subst_weight, GaussianRationalFiniteSum.subst_sum,
          GaussianRationalMetric.subst_qsub, GaussianRationalHorner.subst_qmul]
  have gaussianEq : Γ ⊢[PRAAx] gaussian p ((J*e)*i) (b*F) c d Z ≐ gaussian p (k*F) (b*F) c d Z := by
    ipra_congr (gaussian (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p, coeff, .eqRefl (b*F), .eqRefl c, .eqRefl d, .eqRefl Z] using [subst_gaussian]
  have pointEq : Γ ⊢[PRAAx] point false ((J*e)*i) (b*F) ≐ point false (k*F) (b*F) := by
    ipra_congr (point false (var 0) (var 1) : PTm 2) with [coeff, .eqRefl (b*F)] using [subst_point]
  have slice := momentEq.eqTrans (moment_cancel p R k b one C E N c d F hb hE hN hF)
  have model : Γ ⊢[PRAAx] oddGaussian p ((J*e)*i) (b*F) c d Z ≐ oddGaussian p k b c d Z :=
    qmul_congr (qmul_congr (.eqRefl _) (pointEq.eqTrans (point_cancel false k b F hb hF)))
      (gaussianEq.eqTrans (qmul_congr (.eqRefl Z) (weight_cancel p k b d (num 4*c) F hb h4 hF)))
  exact distance_congr slice model (.eqRefl _) (.eqRefl _)
    (cofinal_odd_transform_ratio (fun W => J*adjust W) B t (J*e) b c d i grow hi cap heJ hb hc hd)

#print axioms enlarged_odd_integer_mesh_transform_ratio

end LeanProofs.IPRA.Analysis.GaussianFourierOddIntegerMesh
