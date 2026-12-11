import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripExponentCoordinates
import IPRADerivations.Foundations.PowerTactics

/-! # Exponential damping on the horizontal edges of the theta strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripHorizontalExponent

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open TwistThetaStripDampedPolynomial (exponent)
open TwistThetaStripExponentCoordinates
  (node realNumerator realDenominator real_exponent_represents real_denominator_positive slopeNumerator slopeDenominator)
open TwistThetaStripNormalizationSchedule
  (slopeIndex dampingDenominator damping_denominator_positive stripHeight)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open RationalSupMetric (denominatorOf)
open GaussianEuclideanDistanceName (fraction fraction_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The real linear part is at most `J` on the whole width of the strip. -/
theorem linear_upper (S k p A D : PTm n) (hx : Γ ⊢[PRAAx] le (two*A) (num 3*D)) :
    Γ ⊢[PRAAx] le (slopeNumerator S k p*A) (slopeDenominator p*slopeIndex S k*D) := by
  let L := CountedDiskDyadicLog.logTwo p
  have log := GaussianRationalMetric.comparison_to_cleared (Γ := Γ) L (fraction one one) (numerator L) one
    (denominatorOf L) one (natural_representation L (CountedDiskDyadicLog.logTwo_sign p))
    (fraction_represents _ _ (le_refl one)) (CountedDiskDyadicLog.logTwo_upper p)
  have prod := Common.mul_le_mul log hx
  exact le_congr (by unfold slopeNumerator; dsimp only [L]; ipra_ring)
    (by unfold slopeDenominator; dsimp only [L]; ipra_ring) (mul_le_mul_left (slopeIndex S k) prod)

private theorem height_pays_slope (S k h : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (slopeIndex S k) (stripHeight S k h) := by
  let T := pw S k
  have onePower : Γ ⊢[PRAAx] pw S one ≐ S := by ipra_pow_eq
  have hST := le_congr onePower (.eqRefl _) (pw_le_pw_exp hS hk)
  have powBound := mul_le_mul_left T (pw_le_pw (num 4) hST)
  have left := (GaussianRootSchedule.binary_length_correct (Γ := Γ) (pw S (k+num 4))).andE₂
  have cap : Γ ⊢[PRAAx] le (pw T (num 5)) (stripHeight S k h) := by
    have factor : Γ ⊢[PRAAx] le one (num 65536*dampingDenominator h) := by
      ipra_pos with [damping_denominator_positive (Γ := Γ) h]
    unfold stripHeight
    exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw T (num 5)) factor)
  exact le_trans left (le_trans (le_congr (by ipra_pow_eq using [T]) (by ipra_pow_eq) powBound) cap)

private theorem height_pays_damping (S k h : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (num 4*dampingDenominator h) (stripHeight S k h) := by
  have p : Γ ⊢[PRAAx] le one (pw (pw S k) (num 5)) := pw_one_le (pw_one_le hS k) _
  unfold stripHeight
  exact le_congr (.eqRefl _) (by ipra_ring)
    (mul_le_mul_right (dampingDenominator h) (show _ ⊢[PRAAx] le (num 4) (num 65536*pw (pw S k) (num 5)) from by
      ipra_le! with [p]))

/-- At either horizontal edge, the actual rational exponent has real part
at most minus the same height used in the grid. -/
theorem horizontal_exponent_le (S k h p A D : PTm n) (B : ZT n)
    (hS : Γ ⊢[PRAAx] le one S) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hy : Γ ⊢[PRAAx] zabs B ≐ stripHeight S k h*D) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (exponent S k h p (node A B D)))
      (RationalArithmetic.negative (natCode (stripHeight S k h))) := by
  let C := dampingDenominator h
  let Y := stripHeight S k h
  let J := slopeIndex S k
  let H := slopeDenominator p*D
  let E := C*D*D
  let L := slopeNumerator S k p
  let U := A*A*H+L*A*E+Y*(E*H)
  let V := zabs B*zabs B*H
  have hJ := height_pays_slope S k h hS hk
  have hC := height_pays_damping S k h hS
  have hY : Γ ⊢[PRAAx] le (num 3) Y :=
    le_trans (by ipra_le! with [damping_denominator_positive (Γ := Γ) h]) hC
  have x2 : Γ ⊢[PRAAx] le (two*(A*A)) (zabs B*zabs B) := by
    have hXY := le_trans hx (mul_le_mul_right D hY)
    have le4 := sq_le_sq (le_congr (.eqRefl _) hy.eqSymm hXY)
    exact le_trans (by ipra_le!) le4
  have y2 : Γ ⊢[PRAAx] le (two*C*(J+Y)) (Y*Y) := by
    apply le_trans (mul_le_mul_left (two*C) (show _ ⊢[PRAAx] le (J+Y) (two*Y) from by ipra_le! with [hJ]))
    exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right Y hC)
  have tail : Γ ⊢[PRAAx] le (two*(E*(J+Y))) (zabs B*zabs B) :=
    le_congr (by dsimp only [E]; ipra_ring) (congrMul hy.eqSymm hy.eqSymm)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (D*D) y2))
  have combined : Γ ⊢[PRAAx] le (A*A+E*(J+Y)) (zabs B*zabs B) := by
    apply RationalValueBounds.positive_cancel Common.one_le_two
    ipra_le! with [x2, tail]
  have lin := mul_le_mul_right E (linear_upper S k p A D hx)
  have cap : Γ ⊢[PRAAx] le U V :=
    le_trans (show _ ⊢[PRAAx] le U ((A*A+E*(J+Y))*H) from by dsimp only [U,H,J]; ipra_le! with [lin])
      (mul_le_mul_right H combined)
  apply RationalArithmetic.order_of_representations _ _ _ _ _ _
    (real_exponent_represents S k h p A B D hD)
    (RationalRepresentations.represents_negative _ _ _ (natCode_represents Y))
    (real_denominator_positive h p D hD) (le_refl one)
  apply zle_of_toZ (monus V U)
  have eq := natEq (eq_add_of_le cap)
  have sq := zabs_sq (Γ := Γ) B
  simp [zabs, LeanProofs.IPRA.Probability.Variance.ad, Q.mk_mul, map_mul] at sq
  dsimp only [U, V, C, J, H, E, L, Y] at eq ⊢
  simp [realNumerator, realDenominator, ZT.toZ_ofNat, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_neg, Q.mk_mul, map_mul] at eq ⊢
  rw [sq] at eq
  linear_combination -eq

#print axioms linear_upper
#print axioms horizontal_exponent_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripHorizontalExponent
