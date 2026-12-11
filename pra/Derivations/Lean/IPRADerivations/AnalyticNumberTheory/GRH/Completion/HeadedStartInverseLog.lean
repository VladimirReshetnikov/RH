import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmSign
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! The rational logarithm samples used at the kernel and argument have
opposite ratios. At one mesh they compare by exact interval inversion. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartInverseLog

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerConstantName (mesh)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (sum_distance)
open GaussianPositiveRationalLogarithm (sample sample_canonical)
open GaussianPositiveRationalLogarithmProperness (sample_interval_error)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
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
  let P := sample p a b
  let N := sample p b a
  let Q := mesh p
  let L := RationalGaussianEmbedding.embed (interval a b Q)
  let L' := RationalGaussianEmbedding.embed (interval b a Q)
  have hU := unit_positive (Γ := Γ) p
  have L'Eq : Γ ⊢[PRAAx] L' ≐ qnegative L :=
    (RationalGaussianEmbedding.embed_congr (inverse_interval a b Q)).eqTrans
      (RationalGaussianEmbedding.embed_negative _)
  have h := sum_distance N L' P L (num 8) (num 8) (unit p) hU
    (sample_interval_error p b a (.andI hb ha)) (sample_interval_error p a b (.andI ha hb))
  have vanish : Γ ⊢[PRAAx] GaussianRationalHorner.qadd L' L ≐ qzero :=
    (GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
      ((qadd_congr (.eqRefl _) L'Eq).eqTrans (GaussianCoefficientNormOrder.qsub_self L))
  have read : Γ ⊢[PRAAx] qsub N (qnegative P) ≐ GaussianRationalHorner.qadd N P :=
    qadd_congr (.eqRefl _) (GaussianDeterminantSignTransport.negative_involution P (sample_canonical p a b))
  exact bound_congr (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _) vanish |>.eqTrans
      (GaussianRationalReconstruction.qsub_zero_right _ (GaussianRationalHorner.qadd_canonical _ _)) |>.eqTrans read.eqSymm)
    (by ipra_ring) (.eqRefl _) h

#print axioms inverse_log_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartInverseLog
