import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripRightExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripInteriorSchedule

/-! # Finite lower comparison for the exponent on the target strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripInteriorExponent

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
open TwistThetaStripNormalizationSchedule (slopeIndex dampingDenominator target_exponent)
open TwistThetaStripInteriorSchedule (gainIndex gain_index_paid gain_index_lower)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open CountedDiskDyadicLog (scaled logTwo logTwo_lower logTwo_sign)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Two dyadic steps pay for division by the quadratic damping term. -/
def interiorIndex (S k : PTm n) : PTm n := two*monus (gainIndex S k) two

/-- The exact finite real exponent on the target strip stays above the
harmonic logarithm at the rounded dyadic index, with the quadratic
damping already paid. -/
theorem exponent_lower (S k h p A D : PTm n) (B : ZT n)
    (hk : Γ ⊢[PRAAx] le one k) (hS : Γ ⊢[PRAAx] le (pw two k) S)
    (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (num 9*D) (k*A)) (hy : Γ ⊢[PRAAx] le (zabs B) (h*D)) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (scaled (interiorIndex S k) (logTwo p))
      (doubleScalar (exponent S k h p (node A B D))) := by
  let J := slopeIndex S k
  let F := logTwo p
  let N := numerator F
  let V := denominatorOf F
  let C := dampingDenominator h
  let H := slopeDenominator p*D
  let E := C*D*D
  let r := gainIndex S k
  let m := interiorIndex S k
  let U := m*N*(E*H)+two*(zabs B*zabs B)*H*V
  let M := two*(A*A*H+slopeNumerator S k p*A*E)*V
  have nv := natural_representation (Γ := Γ) F (logTwo_sign p)
  have lo : Γ ⊢[PRAAx] le V (two*N) :=
    le_congr (Common.mul_one_right _) (mul_comm _ _) (GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
      (fraction_represents one two Common.one_le_two) nv (logTwo_lower p))
  have size : Γ ⊢[PRAAx] le (zabs B*zabs B) E := by
    apply le_trans (sq_le_sq hy)
    unfold E C dampingDenominator
    ipra_le!
  have loss : Γ ⊢[PRAAx] le (two*(zabs B*zabs B)*H*V) (num 4*N*(E*H)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (two*H) (Common.mul_le_mul size lo))
  have rb : Γ ⊢[PRAAx] le (r*(num 3*D)) (two*J*A) := by
    apply RationalValueBounds.positive_cancel hk
    have q := mul_le_mul_right (num 3*D) (gain_index_paid S k hk)
    have ax := target_exponent S k A D hx
    exact le_congr (by ipra_ring) (.eqRefl _) (le_trans q ax)
  have gain : Γ ⊢[PRAAx] le (two*r*N*(E*H)) (two*(slopeNumerator S k p*A*E)*V) := by
    dsimp only [H, slopeNumerator, slopeDenominator, J, N, V, F] at rb ⊢
    exact le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_right (two*numerator (logTwo p)*E*denominatorOf (logTwo p)) rb)
  have twoLe : Γ ⊢[PRAAx] le two r := le_trans (by ipra_le!) (gain_index_lower S k hk hS)
  have lossCovered : Γ ⊢[PRAAx] m+num 4 ≐ two*r := by
    dsimp only [m, interiorIndex]
    exact (by ipra_ring : Γ ⊢[PRAAx] two*monus r two+num 4 ≐ two*(two+monus r two)).eqTrans
      (congrMul (.eqRefl two) (eq_add_of_le twoLe).eqSymm)
  have payment : Γ ⊢[PRAAx] le U M := by
    have sum := add_le_add₂ (le_refl (m*N*(E*H))) loss
    have folded : Γ ⊢[PRAAx] m*N*(E*H)+num 4*N*(E*H) ≐ two*r*N*(E*H) :=
      (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (m+num 4)*N*(E*H)).eqTrans
        (congrMul (congrMul lossCovered (.eqRefl N)) (.eqRefl _))
    have spare := mul_le_mul_right (Γ := Γ) (two*V) (le_add_left (slopeNumerator S k p*A*E) (A*A*H))
    exact le_trans (le_congr (.eqRefl _) folded sum)
      (le_trans gain (le_congr (by ipra_ring) (by dsimp only [M]; ipra_ring) spare))
  have hE := real_denominator_positive h p D hD
  have rr := real_exponent_represents S k h p A B D hD
  have double := scalar_add_same _ _ _ _ _ hE rr rr
  have scaledRep : Γ ⊢[PRAAx] RationalArithmetic.represents (scaled m F) (ZT.ofNat (m*N)) V := by
    have rep := RationalRepresentations.represents_multiply _ _ _ _ _ _
      (fraction_represents m one (le_refl one)) nv
    apply scalar_congr (.eqRefl _) _ (one_mul _) rep
    apply ZT.derive
    simp [N, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  apply RationalArithmetic.order_of_representations _ _ _ _ _ _ scaledRep double
    (RationalArgmin.denominator_positive F) hE
  apply zle_of_toZ (monus M U)
  have eq := natEq (eq_add_of_le payment)
  have sq := zabs_sq (Γ := Γ) B
  simp [zabs, LeanProofs.IPRA.Probability.Variance.ad, Q.mk_mul, map_mul] at sq
  dsimp only [U,M,H,E,J,C,N,F,V] at eq ⊢
  simp [realNumerator, realDenominator, ZT.toZ_ofNat, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, Q.mk_mul, map_mul] at eq ⊢
  rw [sq] at eq
  linear_combination -eq

#print axioms exponent_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripInteriorExponent
