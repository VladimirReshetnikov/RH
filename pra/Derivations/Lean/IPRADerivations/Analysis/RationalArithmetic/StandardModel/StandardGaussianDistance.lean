import IPRADerivations.Analysis.RationalArithmetic.StandardModel.StandardGaussian
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import Mathlib.Analysis.Complex.Norm

/-!
# Standard-model soundness of Gaussian distance comparisons

The exact integer comparison underlying an object distance proof becomes
the usual complex norm inequality under the standard reading. The same
statement applies in any context validated by the given valuation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianDistance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussian
open ComplexLogarithmRemainder (re im normSq scale)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)

variable {k : Nat}

/-- The complex reading of an original Gaussian integer numerator. -/
noncomputable def readGaussianInteger (z : PTm k) (e : Fin k → Nat) : ℂ :=
  ⟨readInteger (re z) e, readInteger (im z) e⟩

private theorem readInteger_sub (x y : ZT k) (e : Fin k → Nat) :
    readInteger (x-y) e = readInteger x e-readInteger y e := by
  change (termValue (x.pos+y.neg) e : ℝ) - termValue (x.neg+y.pos) e = _
  simp only [eval_add, Nat.cast_add, readInteger]
  ring

private theorem read_integer_difference (u v : PTm k) (e : Fin k → Nat) :
    readGaussianInteger (GaussianRootAlgebra.sub u v) e =
      readGaussianInteger u e - readGaussianInteger v e :=
  Complex.ext
    ((readInteger_eq _ _ e (by apply ZT.derive; rw [GaussianRootAlgebra.re_sub, ZT.toZ_sub])).trans (readInteger_sub _ _ e))
    ((readInteger_eq _ _ e (by apply ZT.derive; rw [GaussianRootAlgebra.im_sub, ZT.toZ_sub])).trans (readInteger_sub _ _ e))

private theorem read_norm_sq (z : PTm k) (e : Fin k → Nat) :
    (termValue (normSq z) e : ℝ) = Complex.normSq (readGaussianInteger z e) := by
  have sq (x y : PTm k) :
      ((termValue (monus x y) e : ℝ) + termValue (monus y x) e)^2 =
        ((termValue x e : ℝ) - termValue y e)^2 := by
    have h := congrArg (fun n : Nat => (n : ℝ)) (StandardArithmetic.eval_eq e (Probability.Variance.ad_sq x y))
    simp only [eval_mul, eval_add, Nat.cast_mul, Nat.cast_add] at h
    linear_combination h
  simp only [normSq, eval_add, eval_mul, Nat.cast_add, Nat.cast_mul,
    readGaussianInteger, Complex.normSq_apply, readInteger]
  linear_combination sq (re z).pos (re z).neg + sq (im z).pos (im z).neg

theorem read_represented_div (q z D : PTm k) (e : Fin k → Nat)
    (rep : ([] : List (Fm PTm k)) ⊢[PRAAx] GaussianRationalHorner.represents q z D)
    (hD : 0 < termValue D e) :
    readGaussian q e = readGaussianInteger z e / (termValue D e : ℂ) := by
  rw [readGaussian_represented q z D e rep hD]
  exact Complex.ext (Complex.div_natCast_re (readGaussianInteger z e) _).symm
    (Complex.div_natCast_im (readGaussianInteger z e) _).symm

/-- The squared norm of the raw numerator is the squared norm of the
read value multiplied by the square of its raw denominator. -/
theorem read_raw_norm_sq (q : PTm k) (e : Fin k → ℕ) :
    (termValue (normSq (rawGaussian q)) e : ℝ) =
      (termValue (rawDen q) e : ℝ)^2*‖readGaussian q e‖^2 := by
  have hD : 0 < termValue (rawDen q) e := (holds_le one _ e).1
    (naturalTerms_sound (raw_den_positive (Γ := []) q) e (by simp))
  rw [read_norm_sq, ← Complex.sq_norm,
    read_represented_div q (rawGaussian q) (rawDen q) e (raw_represents q) hD,
    Complex.norm_div, Complex.norm_natCast]
  field_simp [(Nat.cast_pos.mpr hD).ne']

private theorem common_representations (q r : PTm k) (Γ : List (Fm PTm k)) :
    let D := rawDen q * rawDen r
    let z := scale (rawDen r) (rawGaussian q)
    let w := scale (rawDen q) (rawGaussian r)
    (Γ ⊢[PRAAx] GaussianRationalHorner.represents q z D) ∧
      (Γ ⊢[PRAAx] GaussianRationalHorner.represents r w D) :=
  ⟨GaussianRationalHorner.represents_rescale _ _ _ _ (raw_represents _),
    GaussianRationalHorner.represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _)
      (mul_comm _ _) (GaussianRationalHorner.represents_rescale _ _ _ _ (raw_represents _))⟩

/-- Soundness of an object Euclidean distance bound in the ordinary complex norm. -/
theorem distance_sound {Γ : List (Fm PTm k)} {q r A B : PTm k} (e : Fin k → Nat)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded q r A B) :
    ‖readGaussian q e - readGaussian r e‖ ≤ (termValue A e : ℝ) / termValue B e := by
  let D := rawDen q * rawDen r
  let z := scale (rawDen r) (rawGaussian q); let w := scale (rawDen q) (rawGaussian r)
  let a : ℝ := termValue A e; let b : ℝ := termValue B e; let d : ℝ := termValue D e
  let u := readGaussianInteger (GaussianRootAlgebra.sub z w) e
  have dp : 0 < termValue D e := (holds_le one D e).1
    (naturalTerms_sound (GaussianRationalHorner.positive_product (Γ := []) _ _ (raw_den_positive q) (raw_den_positive r)) e (by simp))
  have dpos : 0 < d := Nat.cast_pos.mpr dp
  have bpos : 0 < b := Nat.cast_pos.mpr ((holds_le one B e).1 (naturalTerms_sound hB e valid))
  have hs := (holds_le _ _ e).1 (naturalTerms_sound
    ((GaussianRationalMetric.bounded_difference_iff q r z w D A B
      (GaussianRationalHorner.positive_product _ _ (raw_den_positive q) (raw_den_positive r)) hB
      (common_representations q r Γ).1 (common_representations q r Γ).2).iffMp h) e valid)
  simp only [eval_mul] at hs
  have hsq : b^2 * ‖u‖^2 ≤ a^2 * d^2 := by
    rw [Complex.sq_norm, ← read_norm_sq]; simp only [pow_two, a, b, d]; exact_mod_cast hs
  rw [read_represented_div q z D e (common_representations q r []).1 dp,
    read_represented_div r w D e (common_representations q r []).2 dp,
    ← sub_div, ← read_integer_difference, Complex.norm_div, Complex.norm_natCast]
  apply (div_le_div_iff₀ dpos bpos).2
  nlinarith only [hsq, mul_nonneg (norm_nonneg u) bpos.le, mul_nonneg (Nat.cast_nonneg (termValue A e) : 0 ≤ a) dpos.le]

/-- Soundness of an object norm lower bound in the ordinary complex norm. -/
theorem lower_sound {Γ : List (Fm PTm k)} {q A B : PTm k} (e : Fin k → Nat)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower q A B) :
    (termValue A e : ℝ) / termValue B e ≤ ‖readGaussian q e‖ := by
  let D := rawDen q; let z := rawGaussian q
  let a : ℝ := termValue A e; let b : ℝ := termValue B e; let d : ℝ := termValue D e
  let u := readGaussianInteger z e
  have dp : 0 < termValue D e := (holds_le one D e).1 (naturalTerms_sound (raw_den_positive (Γ := []) q) e (by simp))
  have dpos : 0 < d := Nat.cast_pos.mpr dp
  have bpos : 0 < b := Nat.cast_pos.mpr ((holds_le one B e).1 (naturalTerms_sound hB e valid))
  have hs := (holds_le _ _ e).1 (naturalTerms_sound
    (GaussianRationalLowerBounds.lower_to_cleared q z D A B (raw_den_positive q) hB (raw_represents q) h) e valid)
  simp only [eval_mul] at hs
  have hsq : a^2 * d^2 ≤ b^2 * ‖u‖^2 := by
    rw [Complex.sq_norm, ← read_norm_sq]; simp only [pow_two, a, b, d]; exact_mod_cast hs
  rw [read_represented_div q z D e (raw_represents q) dp, Complex.norm_div, Complex.norm_natCast]
  apply (div_le_div_iff₀ bpos dpos).2
  nlinarith only [hsq, mul_nonneg (Nat.cast_nonneg (termValue A e) : 0 ≤ a) dpos.le, mul_nonneg (norm_nonneg u) bpos.le]

/-- A norm comparison in the standard model satisfies the original rational guard. -/
theorem lower_complete (q A B : PTm k) (e : Fin k → Nat)
    (hB : 0 < termValue B e) (h : (termValue A e : ℝ) / termValue B e ≤ ‖readGaussian q e‖) :
    naturalTerms.Holds (GaussianRationalLowerBounds.lower q A B) e := by
  let D := rawDen q; let z := rawGaussian q
  let a : ℝ := termValue A e; let b : ℝ := termValue B e; let d : ℝ := termValue D e
  let u := readGaussianInteger z e
  have dp : 0 < termValue D e := (holds_le one D e).1 (naturalTerms_sound (raw_den_positive (Γ := []) q) e (by simp))
  have dpos : 0 < d := Nat.cast_pos.mpr dp
  have bpos : 0 < b := Nat.cast_pos.mpr hB
  rw [read_represented_div q z D e (raw_represents q) dp, Complex.norm_div, Complex.norm_natCast] at h
  have cmp : a * d ≤ ‖u‖ * b := (div_le_div_iff₀ bpos dpos).1 h
  have sq : a^2 * d^2 ≤ b^2 * ‖u‖^2 := by
    nlinarith only [cmp, mul_nonneg (Nat.cast_nonneg (termValue A e) : 0 ≤ a) dpos.le]
  rw [Complex.sq_norm, ← read_norm_sq] at sq
  exact naturalTerms_sound
    (GaussianRationalLowerBounds.lower_from_representation q z D A B
      (raw_den_positive q) Prf.hyp1 (raw_represents q) Prf.hyp0) e (by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · apply (holds_le _ _ e).2; simp only [eval_mul]; simp only [pow_two, a, b, d] at sq; exact_mod_cast sq
    · rw [List.mem_singleton.mp hφ]; exact (holds_le one B e).2 hB)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianDistance
