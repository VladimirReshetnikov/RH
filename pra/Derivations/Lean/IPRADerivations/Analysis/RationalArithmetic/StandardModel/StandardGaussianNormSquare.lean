import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.StandardModel.StandardGaussianCoefficientError

/-! # Standard values of normalized fractions and squared Gaussian norms -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianNormSquare

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (holds_le eval_mul)
open StandardGaussian (readGaussian readRational readRational_congr readInteger readInteger_nat read_represented_model)
open StandardGaussianCoefficientError (read_add read_multiply read_rationalLE_iff)
open RationalArgmin (rationalLE)
open GaussianRationalMetric (bounded squaredTolerance)
open GaussianRationalLowerBounds (lower)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ}

theorem read_normalize (a : ZT n) (S : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readRational (normalize a S) e = readInteger a e / (termValue S e : ℝ) := by
  have h := normalize_preserves_value (Γ := [le one S]) a S Prf.hyp0
  have hp : naturalTerms.Holds (le one S) e := (holds_le _ _ e).2 hS
  exact read_represented_model _ _ _ e (naturalTerms_sound h e (by simpa using hp)) hS

/-- A pair of signed numerators normalized to the same positive denominator. -/
theorem read_normalized_pair (u v : ZT n) (S : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (pairT (normalize u S) (normalize v S)) e =
      ⟨readInteger u e / (termValue S e : ℝ), readInteger v e / (termValue S e : ℝ)⟩ := by
  rw [readGaussian, readRational_congr e (fst_pair _ _), readRational_congr e (snd_pair _ _),
    read_normalize u S e hS, read_normalize v S e hS]

/-- The squared modulus used in rational comparisons. -/
abbrev normSquare (z : PTm n) : PTm n := GaussianRationalMetric.qnormSq z

theorem read_normSquare (v : PTm n) (e : Fin n → ℕ) :
    readRational (normSquare v) e = ‖readGaussian v e‖^2 := by
  rw [normSquare,GaussianRationalMetric.qnormSq,read_add,read_multiply,read_multiply,Complex.sq_norm]
  change _ = readRational (fstT v) e*readRational (fstT v) e+
    readRational (sndT v) e*readRational (sndT v) e
  rfl

/-- The encoded squared tolerance reads as the square of the actual ratio. -/
theorem read_squaredTolerance (A B : PTm n) (e : Fin n → ℕ) (hB : 0 < termValue B e) :
    readRational (squaredTolerance A B) e = ((termValue A e : ℝ) / termValue B e)^2 := by
  rw [squaredTolerance, read_normalize _ _ _ (by rw [eval_mul]; exact Nat.mul_pos hB hB),
    readInteger_nat, eval_mul, eval_mul, div_pow, pow_two, pow_two, Nat.cast_mul, Nat.cast_mul]

/-- Upper and lower comparison tests reflect the two orders on the norm. -/
theorem read_bounded_iff (p A B : PTm n) (e : Fin n → ℕ) (hB : 0 < termValue B e) :
    naturalTerms.Holds (bounded p A B) e ↔
      ‖readGaussian p e‖ ≤ (termValue A e : ℝ) / termValue B e := by
  change naturalTerms.Holds (RationalArgmin.rationalLE (normSquare p) (squaredTolerance A B)) e ↔ _
  rw [read_rationalLE_iff, read_normSquare, read_squaredTolerance A B e hB,
    sq_le_sq₀ (norm_nonneg _) (by positivity)]

theorem read_lower_iff (p A B : PTm n) (e : Fin n → ℕ) (hB : 0 < termValue B e) :
    naturalTerms.Holds (lower p A B) e ↔
      (termValue A e : ℝ) / termValue B e ≤ ‖readGaussian p e‖ := by
  change naturalTerms.Holds (RationalArgmin.rationalLE (squaredTolerance A B) (normSquare p)) e ↔ _
  rw [read_rationalLE_iff, read_normSquare, read_squaredTolerance A B e hB,
    sq_le_sq₀ (by positivity) (norm_nonneg _)]

theorem norm_of_bound (p A B : PTm n) (e : Fin n → ℕ)
    (hB : 0 < termValue B e) (h : naturalTerms.Holds (bounded p A B) e) :
    ‖readGaussian p e‖ ≤ (termValue A e : ℝ)/(termValue B e : ℝ) :=
  (read_bounded_iff p A B e hB).mp h

/-- The vertex test has literal numerator one and a squared denominator. -/
theorem read_vertexGuard_iff (v D : PTm n) (e : Fin n → ℕ) (hD : 0 < termValue D e) :
    naturalTerms.Holds (rationalLE (normalize (ZT.ofNat one) (D*D)) (normSquare v)) e ↔
      1/(termValue D e : ℝ) ≤ ‖readGaussian v e‖ := by
  have hd : 0 < termValue (D*D) e := by rw [eval_mul]; exact Nat.mul_pos hD hD
  rw [read_rationalLE_iff, read_normalize _ _ _ hd, readInteger_nat, read_normSquare,
    show termValue (one : PTm n) e = 1 from rfl, eval_mul, Nat.cast_one, Nat.cast_mul,
    ← pow_two, ← one_div_pow, sq_le_sq₀ (by positivity) (norm_nonneg _)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianNormSquare
