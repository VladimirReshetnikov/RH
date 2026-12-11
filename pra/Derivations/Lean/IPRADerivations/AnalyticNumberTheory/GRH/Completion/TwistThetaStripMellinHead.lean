import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDirectHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinColumnEnds

/-! Integrate the possible inverse square root at the start of a Mellin
column. The bound uses only the unit norm of the Gaussian sample, so the
same argument covers the even and odd inducing characters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinHead

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (powerData powerF power_regular)
open GaussianExponentialRealPart (squarePrecision)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_two_errors norm_from_distance_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open TwistThetaNaturalRadiusFold (radiusRows bounded_by_natural_fold)
open TwistThetaReciprocalDirectHead (power_radius)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightNamedKernel (namedBody namedData namedQuadrature named_at subst_namedData)
open TwistThetaRightPhase (rawPhase)
open TwistThetaSquareRootMesh (increment incrementBody scale increment_at increment_budget increment_square_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cell (i k V j p z r w R B H L : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H)
    (mesh : Γ ⊢[PRAAx] H*L ≐ V) (hi : Γ ⊢[PRAAx] lt i L)
    (src : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) :
    Γ ⊢[PRAAx] bounded (inst2 namedBody i (namedData k V j p z r w B))
      (num 24*scale H*increment (scale L) i) V := by
  let a := succ i
  let M := scale H
  let u := increment (scale L) i
  let Q := num 8*M*u
  let s := shifted w B
  let x := powerData s B a V
  let q := squarePrecision powerF r x
  have ha := Common.one_le_succ (Γ := Γ) i
  have hV := le_congr (.eqRefl _) mesh (positive_product H L hH hL)
  have small : Γ ⊢[PRAAx] le a V := le_trans hi (le_congr (one_mul L) mesh (mul_le_mul_right L hH))
  have edge := le_trans (increment_budget L hL).andE₁
    (increment_square_lower (scale L) i (by ipra_pos using [scale]))
  have sq : Γ ⊢[PRAAx] le (two*V) (Q*Q*a) := by
    have h := Common.mul_le_mul (increment_budget H hH).andE₁ edge
    exact le_congr (congrMul (.eqRefl two) mesh) (by unfold Q M u a; ipra_ring)
      (le_trans (mul_le_mul_left two h) (mul_le_mul_right _ (show Γ ⊢[PRAAx] le two (num 4) by ipra_le!)))
  have hQ : Γ ⊢[PRAAx] le one Q := by
    apply Common.le_of_sq_le
    apply Common.mul_cancel_le ha
    exact le_trans (by ipra_le! with [small] using [a]) (le_congr (.eqRefl _) (mul_comm _ _) sq)
  have time : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source s B a V :=
    .andI src.andE₂.andE₁.andE₁ (.andI ha hV)
  have reg := GaussianNameEquivalence.point_at powerF x r q (power_regular s B a V time)
  have dist := distance_two_errors _ _ (unit r) (unit q) one (unit_positive r) (unit_positive q)
    (le_refl one) (unit_positive r) (unit_positive q) reg
  have obs := power_radius r s R B a V Q (.andI src (.andI (.andI ha hV) small)) sq
  have raw : Γ ⊢[PRAAx] bounded (rawPhase r s B a V) (two+Q) one :=
    norm_from_distance_same (le_refl one) dist obs
  have weight := bounded_product_one_right hV (radius_bounded one V hV) raw
  have theta := (sample_bounds (succ k*a) V j z p (positive_product _ _ (Common.one_le_succ k) ha) hV hj).andE₁
  have row := bounded_product_one_right hV weight theta
  exact bound_congr (named_at i k V j p z r w B).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hV hV (mul_le_mul_right V
      (by ipra_le! with [hQ] using [Q, M, u])) row)

/-- For a column starting at reciprocal time 1/H, the discarded prefix
costs at most 240/P whenever P² ≤ H. The observation clock is arbitrary. -/
theorem column_head (L k V j p z r w R B H P : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (hL : Γ ⊢[PRAAx] le one L) (hP : Γ ⊢[PRAAx] le one P)
    (mesh : Γ ⊢[PRAAx] H*L ≐ V) (paid : Γ ⊢[PRAAx] le (P*P) H)
    (src : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) :
    Γ ⊢[PRAAx] bounded (namedQuadrature L k V j p z r w B) (num 240) P := by
  let x := namedData k V j p z r w B
  let F := num 24*scale H
  have hH := le_trans (positive_product P P hP hP) paid
  have hV := le_congr (.eqRefl _) mesh (positive_product H L hH hL)
  have rows : Γ ⊢[PRAAx] radiusRows namedBody incrementBody L x (scale L) F V := by
    unfold radiusRows
    ipra_enter [hi] with [hj,hL,hH,mesh,src] using [x,F,subst_namedData, TwistThetaSquareRootMesh.subst_scale,
      GaussianEulerLowerPowerCoefficients.subst_source,subst_shifted]
    ipra_scope i sh Δ
    rw [increment_at]
    exact cell i (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh R) (sh B) (sh H) (sh L)
      hj hL hH mesh hi src
  have sum := bounded_by_natural_fold namedBody incrementBody L x (scale L) F V hV rows
  have root : Γ ⊢[PRAAx] le (scale H*P) (two*H) :=
    Common.le_of_sq_le (le_congr (by unfold scale; ipra_ring) (by ipra_ring)
      (Common.mul_le_mul (TwistCharacterPowerBound.upper_root_square H hH) paid))
  have total := Common.mul_le_mul root (increment_budget L hL).andE₂
  exact bounded_radius_mono _ _ _ _ _ hV hP (le_congr (by unfold F; ipra_ring)
    ((by ipra_ring : Γ ⊢[PRAAx] num 24*(two*H*(num 5*L)) ≐ num 240*(H*L)).eqTrans
      (congrMul (.eqRefl _) mesh)) (mul_le_mul_left (num 24) total)) sum

#print axioms column_head

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinHead
