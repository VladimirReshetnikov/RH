import IPRADerivations.Analysis.Geometry.Distances.GaussianRationalRelativeTriangle
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.RationalSquareRootBounds
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.CongruenceTactic

/-! A weighted squared-norm comparison under a finite Gaussian
perturbation, with no square-root observation of the time factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightedNormVariation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (canonical qadd scalar_congr)
open GaussianRationalMetric (qnormSq qsub qnormSq_represents bounded_to_cleared distanceBounded
  comparison_to_cleared comparison_of_cleared)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents nonnegative_of_representation)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (represents multiply multiply_monotone order_of_representations)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNonnegativePowers (fraction_multiply)
open RationalConvexClockRescale (fraction_rescale)
open RationalSquareRootBounds (square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedNorm (z U V : PTm n) : PTm n := multiply (fraction U V) (qnormSq z)

private theorem weighted_represents (z U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] represents (weightedNorm z U V) (ZT.ofNat (U*normSq (rawGaussian z)))
      (V*(rawDen z*rawDen z)) := by
  have norm := qnormSq_represents z _ _ (raw_den_positive (Γ := Γ) z) (raw_represents z)
  apply scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ (fraction_represents U V hV) norm)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]

/-- Rescale an upper bound for `sqrt(U/V) * ‖z‖` to an upper bound
for `sqrt(V/U) * ‖z‖`. The bound remains a square of a rational. -/
theorem reciprocal_weighted_cap (z U V S H : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (cap : Γ ⊢[PRAAx] rationalLE (weightedNorm z U V) (fraction (S*S) (H*H))) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm z V U) (fraction ((S*V)*(S*V)) ((H*U)*(H*U))) := by
  have hE := raw_den_positive (Γ := Γ) z
  have hOld : Γ ⊢[PRAAx] le one (H*H) := by ipra_pos with [hH]
  have hNew : Γ ⊢[PRAAx] le one ((H*U)*(H*U)) := by ipra_pos with [hH, hU]
  have hDen : Γ ⊢[PRAAx] le one (U*(rawDen z*rawDen z)) := by ipra_pos with [hU, hE]
  have cleared := comparison_to_cleared _ _ _ _ _ _ (weighted_represents z U V hV)
    (fraction_represents _ _ hOld) cap
  apply comparison_of_cleared _ _ _ _ _ _ hDen hNew (weighted_represents z V U hU)
    (fraction_represents _ _ hNew)
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (V*U) cleared)

/-- If `U/V ≤ J²`, a perturbation of radius `C/D` adds at most
`J*C/D` to any upper bound for the weighted norm. The statement uses
squared norm comparisons on both sides. -/
theorem weighted_norm_upper (z w U V J C D S H : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (hH : Γ ⊢[PRAAx] le one H)
    (ceiling : Γ ⊢[PRAAx] le U (J*J*V)) (canonicalZ : Γ ⊢[PRAAx] canonical z)
    (near : Γ ⊢[PRAAx] distanceBounded z w C D)
    (old : Γ ⊢[PRAAx] rationalLE (weightedNorm w U V) (fraction (S*S) (H*H))) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm z U V)
      (fraction ((S*D+J*C*H)*(S*D+J*C*H)) ((H*D)*(H*D))) := by
  let K := H*D
  let E := U*V*(K*K)
  let P := U*(V*V)
  let A := V*(S*D)
  let B := V*(J*C*H)
  let L := S*D+J*C*H
  let e := qsub z w
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hU, hV, hD, hH] using [E, K]
  have hP : Γ ⊢[PRAAx] le one P := by ipra_pos with [hU, hV] using [P]
  have hK : Γ ⊢[PRAAx] le one (K*K) := by ipra_pos with [hD, hH] using [K]
  have denH : Γ ⊢[PRAAx] le one (H*H) := by ipra_pos with [hH]
  have dw := raw_den_positive (Γ := Γ) w
  have de := raw_den_positive (Γ := Γ) e
  have dw2 : Γ ⊢[PRAAx] le one (rawDen w*rawDen w) := by ipra_pos with [dw]
  have de2 : Γ ⊢[PRAAx] le one (rawDen e*rawDen e) := by ipra_pos with [de]
  have cw := comparison_to_cleared _ _ _ _ _ _
    (weighted_represents w U V hV) (fraction_represents (S*S) (H*H) denH) old
  have left : Γ ⊢[PRAAx] rationalLE (qnormSq w) (fraction (A*A) E) := by
    apply comparison_of_cleared _ _ _ _ _ _ dw2 hE (qnormSq_represents w _ _ dw (raw_represents w))
      (fraction_represents _ _ hE)
    exact le_congr (by dsimp only [A, E, K]; ipra_ring) (by dsimp only [A, E, K]; ipra_ring)
      (mul_le_mul_right (V*(D*D)) cw)
  have ce := bounded_to_cleared e (rawGaussian e) (rawDen e) C D de hD (raw_represents e) near
  have right : Γ ⊢[PRAAx] rationalLE (qnormSq e) (fraction (B*B) E) := by
    apply comparison_of_cleared _ _ _ _ _ _ de2 hE (qnormSq_represents e _ _ de (raw_represents e))
      (fraction_represents _ _ hE)
    have pay := mul_le_mul_right (V*(H*H)*(C*C)*(rawDen e*rawDen e)) ceiling
    exact le_trans (le_congr (by dsimp only [E, K]; ipra_ring) (by ipra_ring)
      (mul_le_mul_right (U*V*(H*H)) ce))
      (le_congr (.eqRefl _) (by dsimp only [B]; ipra_ring) pay)
  have triangle := GaussianRationalRelativeTriangle.relative_triangle w e A B E hE left right
  have zRead := GaussianRationalLinearProduct.add_sub_right w z canonicalZ
  have normRead : Γ ⊢[PRAAx] qnormSq (qadd w e) ≐ qnormSq z := by
    ipra_congr (qnormSq (var 0) : PTm 1) with [zRead]
  have unweighted := rationalLE_congr normRead (.eqRefl _) triangle
  have sign := nonnegative_of_representation (fraction U V) U V hV (fraction_represents U V hV)
  have multiplied := multiply_monotone (fraction U V) _ _ sign unweighted
  have read : Γ ⊢[PRAAx] fraction (U*((A+B)*(A+B))) (V*E) ≐ fraction ((L*L)*P) ((K*K)*P) := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2)
      with [(by dsimp only [A, B, L, P]; ipra_ring), (by dsimp only [E, P]; ipra_ring)]
  exact rationalLE_congr (.eqRefl _) ((fraction_multiply _ _ _ _ hV hE).eqTrans
    (read.eqTrans (fraction_rescale (L*L) (K*K) P hK hP))) multiplied

/-- Recover the signed scalar order from an upper bound on the square. -/
theorem scalar_le_of_square_bound (r A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (bound : Γ ⊢[PRAAx] rationalLE (square r) (fraction (A*A) (B*B))) :
    Γ ⊢[PRAAx] rationalLE r (fraction A B) := by
  let z := numeratorOf r
  let M := Foundations.GapDecision.zabs z
  let D := denominatorOf r
  have hD := RationalArgmin.denominator_positive (Γ := Γ) r
  have hBB : Γ ⊢[PRAAx] le one (B*B) := by ipra_pos with [hB]
  have rep := RationalRepresentations.represents_self (Γ := Γ) r
  have sq : Γ ⊢[PRAAx] represents (square r) (ZT.ofNat (M*M)) (D*D) := by
    apply scalar_congr (.eqRefl _) ?_ (.eqRefl _)
      (RationalRepresentations.represents_multiply r r z z D D rep rep)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, M, Foundations.GapDecision.zabs_sq]
  have cleared := comparison_to_cleared _ _ _ _ _ _ sq (fraction_represents (A*A) (B*B) hBB) bound
  have rooted : Γ ⊢[PRAAx] le (B*M) (A*D) := nat_sqrt_mono
    (le_congr (by ipra_ring) (by ipra_ring) cleared)
  have signed := PolynomialBisection.zle_scale B (GaussianRelativeNormTriangle.signed_le_absolute (Γ := Γ) z)
  apply order_of_representations _ _ z (ZT.ofNat A) D B rep (fraction_represents A B hB) hD hB
  ipra_zle! with [signed, rooted] using [M]

#print axioms reciprocal_weighted_cap
#print axioms weighted_norm_upper
#print axioms scalar_le_of_square_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightedNormVariation
