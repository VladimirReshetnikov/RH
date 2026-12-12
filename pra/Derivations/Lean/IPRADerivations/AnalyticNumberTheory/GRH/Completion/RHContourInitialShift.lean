import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPlainChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EndpointDecayRow

/-! Shift the exponent up once before the spectral comparison.
Shifting it back gives the harmonic factor needed to sum the error
over the whole window. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialShift

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridPoint (re_point re_shifted)
open EndpointDecayRow (shifted_down)
open FarRightPrincipalChart (shifted_value)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerIntegrationByPartsParameterShift (shifted_coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical ofGaussian_represents scalar_congr)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open MellinBridgePower (mellinPoint)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open RHContourInitialPower (resolution)
open RHContourMellinGrid (ready)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raised (z B : PTm n) := shifted (shifted z B) B

private theorem read (z B : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (raised z B) B ≐ ofGaussian (shifted z B) B :=
  (shifted_coefficient _ _ hb).eqTrans
    ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
      (GaussianRationalLinearProduct.add_sub_right _ _ (ofGaussian_canonical _ _ hb)))

theorem left (a b j : PTm n) (hb : Γ ⊢[PRAAx] le one b) (lo : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (coefficient (raised (mellinPoint a b j (b*one) b) (b*b)) (b*b))) (natCode zero) := by
  let z := mellinPoint a b j (b*one) b
  have hB := Common.one_le_mul b b hb hb
  have rep := scalar_congr (congrFst (read z _ hB)).eqSymm (.eqRefl _) (.eqRefl _)
    (ofGaussian_represents (shifted z (b*b)) _ hB).andE₁
  apply RationalArithmetic.order_of_representations _ _ _ _ (b*b) one rep (natCode_represents zero) hB (le_refl _)
  apply zle_of_toZ (b*monus a b)
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,ZT.toZ_ofNat,re_shifted]
  have e := natEq (eq_add_of_le lo)
  simp only [z,re_point,Q.mk_add,map_add] at e ⊢
  ipra_simps
  linear_combination -(Groth.ι (IPRA.Q.mk Γ b))*e

private theorem difference (z B z' B' u v : PTm n)
    (e : Γ ⊢[PRAAx] coefficient (raised z B) B ≐ qnegative (qsub u qone))
    (e' : Γ ⊢[PRAAx] coefficient (raised z' B') B' ≐ qnegative (qsub v qone)) :
    Γ ⊢[PRAAx] qsub (coefficient (raised z' B') B') (coefficient (raised z B) B) ≐ qsub u v := by
  ipra_gauss_eq with [e,e']

theorem change (a b j a' b' j' R : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hb' : Γ ⊢[PRAAx] le one b')
    (near : Γ ⊢[PRAAx] distanceBounded
      (RetainedHorizontalContourGeometry.point a b j (b*one))
      (RetainedHorizontalContourGeometry.point a' b' j' (b'*one)) two R) :
    Γ ⊢[PRAAx] distanceBounded
      (coefficient (raised (mellinPoint a' b' j' (b'*one) b') (b'*b')) (b'*b'))
      (coefficient (raised (mellinPoint a b j (b*one) b) (b*b)) (b*b)) two R :=
  bound_congr (difference _ _ _ _ _ _
    ((read _ _ (Common.one_le_mul _ _ hb hb)).eqTrans (shifted_value a b j one hb))
    ((read _ _ (Common.one_le_mul _ _ hb' hb')).eqTrans (shifted_value a' b' j' one hb'))).eqSymm
      (.eqRefl _) (.eqRefl _) near

theorem compare (g : Grid) (N i x d L m z B z' B' p R : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d one L m) (hi : Γ ⊢[PRAAx] lt i N)
    (hB : Γ ⊢[PRAAx] le one B) (hB' : Γ ⊢[PRAAx] le one B')
    (hp : Γ ⊢[PRAAx] le m p) (clock : Γ ⊢[PRAAx] le (two*(unit L+one)*unit m) (unit p))
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (resolution L m) R)
    (low : Γ ⊢[PRAAx] rationalLE (fstT (coefficient (raised z B) B)) (natCode zero))
    (near : Γ ⊢[PRAAx] distanceBounded (coefficient (raised z' B') B') (coefficient (raised z B) B) two R) :
    let a := nodeNum g i x
    let b := nodeDen g x
    Γ ⊢[PRAAx] distanceBounded (point p (shifted z B) B a b)
      (point p (shifted z' B') B' a b) (b*num 18) (a*unit m) := by
  intro a b
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have ha := le_trans hb (show Γ ⊢[PRAAx] le b a from le_add_right _ _)
  have hu := Common.one_le_mul _ _ ha (unit_positive (Γ := Γ) m)
  have cap : Γ ⊢[PRAAx] le a (unit L*b) :=
    le_trans (add_le_add_left _ (add_le_add_left _ (le_of_lt hi))) grid.andE₁
  have shift (w D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
      Γ ⊢[PRAAx] distanceBounded (point p (shifted w D) D a b)
        (GaussianRationalHorner.qmul (GaussianDominantPairAlgebra.radiusPoint b a)
          (point p (raised w D) D a b)) b (a*unit m) :=
    distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ ha (unit_positive p)) hu
      (by ipra_le! with [mul_le_mul_left (b*a) clock])
      (shifted_down p _ D a b (unit L) (.andI hD (.andI ha hb)) cap)
  have middle := distance_mul_left ha (unit_positive m) (radius_bounded b a ha)
    (RHContourInitialPower.compare g N i x d L m _ _ _ _ p R grid hi hB hp hR hd low near)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hu (distance_triangle_same _ _ _ _ _ _ hu (shift z B hB) middle)
      (distance_symmetric _ _ _ _ hu (shift z' B' hB')))

#print axioms left
#print axioms change
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialShift
