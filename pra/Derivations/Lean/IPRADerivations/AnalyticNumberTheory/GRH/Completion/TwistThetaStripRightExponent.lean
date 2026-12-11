import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripExponentCoordinates
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant

/-! # Finite right-edge exponent comparison with a dyadic logarithm -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripRightExponent

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialRealPartMajorant (doubleScalar)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open RationalSupMetric (denominatorOf)
open GaussianRationalHorner (scalar_add_same scalar_congr)
open TwistThetaStripDampedPolynomial (exponent)
open TwistThetaStripExponentCoordinates
  (node slopeNumerator slopeDenominator realNumerator realDenominator real_exponent_represents real_denominator_positive)
open TwistThetaStripNormalizationSchedule (slopeIndex dampingDenominator damping_denominator_positive)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open CountedDiskDyadicLog (scaled logTwo logTwo_lower logTwo_sign)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dyadicIndex (S k : PTm n) : PTm n := two*slopeIndex S k+num 9

/-- The real part of the doubled exponent is no larger than
`(2J+9) logTwo(p)` throughout the strip. The sampled harmonic lower
bound `logTwo(p) ≥ 1/2` pays the positive quadratic contribution. -/
theorem doubled_exponent_le (S k h p A D : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le (two*A) (num 3*D)) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (doubleScalar (exponent S k h p (node A B D)))
      (scaled (dyadicIndex S k) (logTwo p)) := by
  let J := slopeIndex S k
  let F := logTwo p
  let N := numerator F
  let V := denominatorOf F
  let C := dampingDenominator h
  let H := slopeDenominator p*D
  let E := C*D*D
  let U := two*(A*A*H+slopeNumerator S k p*A*E)*V
  let M := dyadicIndex S k*N*(E*H)
  have nv := natural_representation (Γ := Γ) F (logTwo_sign p)
  have lo := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (fraction_represents one two Common.one_le_two) nv (logTwo_lower p)
  have c : Γ ⊢[PRAAx] le one C := damping_denominator_positive h
  have square : Γ ⊢[PRAAx] le (two*(A*A)*V) (num 9*N*E) := by
    have f : Γ ⊢[PRAAx] le (num 4*(A*A)) (num 9*(D*D)) :=
      le_congr (by ipra_ring) (by ipra_ring) (sq_le_sq hx)
    have paid : Γ ⊢[PRAAx] le (two*(A*A)*V) (num 4*(A*A)*N) := by
      exact le_congr (by dsimp only [N,V]; ipra_ring) (by dsimp only [N]; ipra_ring)
        (mul_le_mul_left (two*(A*A)) lo)
    exact le_trans paid (le_trans (mul_le_mul_right N f)
      (le_congr (by ipra_ring) (by dsimp only [E]; ipra_ring) (mul_le_mul_right (num 9*N*(D*D)) c)))
  have quad := mul_le_mul_right H square
  have lin : Γ ⊢[PRAAx] le (two*(slopeNumerator S k p*A*E)*V) (two*J*N*(E*H)) := by
    dsimp only [J, H, slopeDenominator, slopeNumerator, N, V, F]
    exact le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_right (two*slopeIndex S k*numerator (logTwo p)*E*denominatorOf (logTwo p)) hx)
  have payment : Γ ⊢[PRAAx] le U M := by
    dsimp only [U,M,dyadicIndex,J]
    ipra_le! with [quad, lin]
  have hE := real_denominator_positive h p D hD
  have rr := real_exponent_represents S k h p A B D hD
  have double := scalar_add_same _ _ _ _ _ hE rr rr
  have scaledRep : Γ ⊢[PRAAx] RationalArithmetic.represents
      (scaled (dyadicIndex S k) F) (ZT.ofNat (dyadicIndex S k*N)) V := by
    have rep := RationalRepresentations.represents_multiply _ _ _ _ _ _
      (fraction_represents (dyadicIndex S k) one (le_refl one)) nv
    apply scalar_congr (.eqRefl _) _ (one_mul _) rep
    apply ZT.derive
    simp [N, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  apply RationalArithmetic.order_of_representations _ _ _ _ _ _ double scaledRep hE
    (RationalArgmin.denominator_positive F)
  apply zle_of_toZ (monus M U+two*(zabs B*zabs B)*H*V)
  have eq := natEq (eq_add_of_le payment)
  have sq := zabs_sq (Γ := Γ) B
  simp [zabs, LeanProofs.IPRA.Probability.Variance.ad, Q.mk_mul, map_mul] at sq
  dsimp only [U,M,H,E,J,C,N,F,V] at eq ⊢
  simp [realNumerator, realDenominator, ZT.toZ_ofNat, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, Q.mk_mul, map_mul] at eq ⊢
  rw [sq]
  linear_combination -eq

#print axioms doubled_exponent_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripRightExponent
