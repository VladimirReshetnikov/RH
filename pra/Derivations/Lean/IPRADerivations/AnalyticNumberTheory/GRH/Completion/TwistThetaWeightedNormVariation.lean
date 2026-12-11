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
      (V*(rawDen z*rawDen z)) :=
  scalar_congr (.eqRefl _) (by apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]) (.eqRefl _)
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ (fraction_represents U V hV)
      (qnormSq_represents z _ _ (raw_den_positive z) (raw_represents z)))

/-- Rescale an upper bound for `sqrt(U/V) * ‖z‖` to an upper bound
for `sqrt(V/U) * ‖z‖`. The bound remains a square of a rational. -/
theorem reciprocal_weighted_cap (z U V S H : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (cap : Γ ⊢[PRAAx] rationalLE (weightedNorm z U V) (fraction (S*S) (H*H))) :
    Γ ⊢[PRAAx] rationalLE (weightedNorm z V U) (fraction ((S*V)*(S*V)) ((H*U)*(H*U))) := by
  have hE := raw_den_positive (Γ := Γ) z
  have hNew : Γ ⊢[PRAAx] le one ((H*U)*(H*U)) := by ipra_pos with [hH, hU]
  exact comparison_of_cleared _ _ _ _ _ _ (by ipra_pos with [hU, hE]) hNew
    (weighted_represents z V U hU) (fraction_represents _ _ hNew)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (V*U)
      (comparison_to_cleared _ _ _ _ _ _ (weighted_represents z U V hV)
        (fraction_represents _ _ (by ipra_pos with [hH])) cap)))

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
  have dw := raw_den_positive (Γ := Γ) w
  have de := raw_den_positive (Γ := Γ) e
  have left : Γ ⊢[PRAAx] rationalLE (qnormSq w) (fraction (A*A) E) :=
    comparison_of_cleared _ _ _ _ _ _ (by ipra_pos with [dw]) hE (qnormSq_represents w _ _ dw (raw_represents w))
      (fraction_represents _ _ hE) (le_congr (by dsimp only [A, E, K]; ipra_ring) (by dsimp only [A, E, K]; ipra_ring)
        (mul_le_mul_right (V*(D*D)) (comparison_to_cleared _ _ _ _ _ _
          (weighted_represents w U V hV) (fraction_represents (S*S) (H*H) (by ipra_pos with [hH])) old)))
  have right : Γ ⊢[PRAAx] rationalLE (qnormSq e) (fraction (B*B) E) :=
    comparison_of_cleared _ _ _ _ _ _ (by ipra_pos with [de]) hE (qnormSq_represents e _ _ de (raw_represents e))
      (fraction_represents _ _ hE) (le_trans (le_congr (by dsimp only [E, K]; ipra_ring) (by ipra_ring)
          (mul_le_mul_right (U*V*(H*H)) (bounded_to_cleared e (rawGaussian e) (rawDen e) C D de hD (raw_represents e) near)))
        (le_congr (.eqRefl _) (by dsimp only [B]; ipra_ring) (mul_le_mul_right (V*(H*H)*(C*C)*(rawDen e*rawDen e)) ceiling)))
  exact rationalLE_congr (.eqRefl _) ((fraction_multiply _ _ _ _ hV hE).eqTrans
    (Prf.eqTrans (by
        change Γ ⊢[PRAAx] _ ≐ fraction _ _
        ipra_congr (fraction (var 0) (var 1) : PTm 2)
          with [(by dsimp only [A, B, L, P]; ipra_ring), (by dsimp only [E, P]; ipra_ring)])
      (fraction_rescale (L*L) (K*K) P hK hP)))
    (multiply_monotone (fraction U V) _ _ (nonnegative_of_representation _ U V hV (fraction_represents U V hV))
      (rationalLE_congr (by ipra_congr (qnormSq (var 0) : PTm 1) with [GaussianRationalLinearProduct.add_sub_right w z canonicalZ])
        (.eqRefl _) (GaussianRationalRelativeTriangle.relative_triangle w e A B E hE left right)))

/-- Recover the signed scalar order from an upper bound on the square. -/
theorem scalar_le_of_square_bound (r A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (bound : Γ ⊢[PRAAx] rationalLE (square r) (fraction (A*A) (B*B))) :
    Γ ⊢[PRAAx] rationalLE r (fraction A B) := by
  let M := Foundations.GapDecision.zabs (numeratorOf r)
  have hD := RationalArgmin.denominator_positive (Γ := Γ) r
  have rep := RationalRepresentations.represents_self (Γ := Γ) r
  have sq : Γ ⊢[PRAAx] represents (square r) (ZT.ofNat (M*M)) (denominatorOf r*denominatorOf r) :=
    scalar_congr (.eqRefl _) (by apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat, M, Foundations.GapDecision.zabs_sq])
      (.eqRefl _) (RationalRepresentations.represents_multiply r r _ _ _ _ rep rep)
  have rooted : Γ ⊢[PRAAx] le (B*M) (A*denominatorOf r) := nat_sqrt_mono
    (le_congr (by ipra_ring) (by ipra_ring)
      (comparison_to_cleared _ _ _ _ _ _ sq (fraction_represents (A*A) (B*B) (by ipra_pos with [hB])) bound))
  have signed := PolynomialBisection.zle_scale B (GaussianRelativeNormTriangle.signed_le_absolute (Γ := Γ) (numeratorOf r))
  apply order_of_representations _ _ (numeratorOf r) (ZT.ofNat A) (denominatorOf r) B rep (fraction_represents A B hB) hD hB
  ipra_zle! with [signed, rooted] using [M]

#print axioms reciprocal_weighted_cap
#print axioms weighted_norm_upper
#print axioms scalar_le_of_square_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightedNormVariation
