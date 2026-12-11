import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmSign
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The rational logarithm samples used at the kernel and argument have
opposite ratios. At one mesh they compare by exact interval inversion. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartInverseLog

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerConstantName (mesh)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRationalLogarithm (sample sample_canonical)
open GaussianPositiveRationalLogarithmProperness (sample_interval_error)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open RationalHarmonicInterval (interval common horizon at_common numerator common_canonical common_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact harmonic interval inversion at one mesh. -/
private theorem inverse_interval (a b Q : PTm n) :
    Γ ⊢[PRAAx] interval b a Q ≐ RationalArithmetic.negative (interval a b Q) := by
  let L := horizon a b Q
  have h : Γ ⊢[PRAAx] le (horizon b a Q) L :=
    le_congr (congrMul (.eqRefl Q) (add_comm a b)) (.eqRefl _) (le_refl L)
  have p := factorial_positive (Γ := Γ) L
  have e : Γ ⊢[PRAAx] common b a Q L ≐ RationalArithmetic.negative (interval a b Q) := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (common_canonical b a Q L) (RationalArithmetic.negative_guard _)
      (common_value b a Q L)
      (RationalRepresentations.represents_negative _ _ _ (common_value a b Q L)) p p
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat]
    simp only [numerator, ZT.toZ]
    ring
  exact (at_common b a Q L h).eqSymm.eqTrans e

/-- Reversing the ratio from the stored kernel supplies the logarithm of
the argument's ratio with the opposite sign and an explicit error. -/
theorem inverse_log_samples (p a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (sample p b a) (qnegative (sample p a b)) (num 16) (unit p) := by
  let L := RationalGaussianEmbedding.embed (interval a b (mesh p))
  have h1 := sample_interval_error p b a (.andI hb ha)
  ipra_rw [inverse_interval a b (mesh p), RationalGaussianEmbedding.embed_negative _] at h1
  have h2 := sample_interval_error p a b (.andI ha hb)
  unfold distanceBounded at *
  have zEq : Γ ⊢[PRAAx] qsub (sample p b a) (qnegative (sample p a b)) ≐
      GaussianRationalHorner.qadd (qsub (sample p b a) (qnegative L)) (qsub (sample p a b) L) := by
    ipra_gauss_eq with [sample_canonical p a b, sample_canonical p b a]
  ipra_bound_arith with [zEq]

#print axioms inverse_log_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartInverseLog
