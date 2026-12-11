import IPRADerivations.Analysis.Gamma.EulerProducts.Approximants.GaussianGammaFiniteApproximantName
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmSign

/-! The integer logarithm in the anchor and the rational logarithm used by
the window agree up to the ordinary sample error at the same mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartLogBridge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open GammaEulerConstantName (mesh)
open GammaEulerMesh (factorial_positive)
open GammaMeshRobinLogBridge (harmonicLog harmonicNumerator)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaFiniteApproximantName (logF log_sample_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open RationalHarmonicInterval (horizon interval numerator common_value common_canonical)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Integer and rational harmonic intervals agree exactly at one mesh.
The factorial denominator can be enlarged from `Q·A` to `Q·(A+1)`
without changing the represented logarithm. -/
theorem harmonic_same_mesh (A Q : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] harmonicLog A Q ≐ interval A one Q := by
  let L := horizon A one Q
  have leftLimit : Γ ⊢[PRAAx] le (Q*A) L := RationalHarmonicInterval.left_horizon A one Q
  have rightLimit : Γ ⊢[PRAAx] le Q (Q*A) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hA)
  have d := factorial_positive (Γ := Γ) (Q*A)
  have e := factorial_positive (Γ := Γ) L
  apply RationalFiniteSum.canonical_equal (harmonicLog A Q) (interval A one Q)
    (harmonicNumerator A Q) (numerator A one Q L) (fact (Q*A)) (fact L)
    (RationalNormalForm.normalize_well_formed _ _ d) (common_canonical A one Q L)
    (RationalIntegerNormalization.normalize_preserves_value _ _ d) (common_value A one Q L) d e
  have hl := natEq (S_denom (Γ := Γ) (le_refl (Q*A)) leftLimit)
  have hr := natEq (S_denom (Γ := Γ) rightLimit leftLimit)
  have base := natEq (congrAp2
    (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB) (Common.mul_one_right (Γ := Γ) Q) (.eqRefl (fact L)))
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [harmonicNumerator, numerator, ZT.toZ]
  ipra_simps
  rw [base]
  linear_combination hr-hl

/-- The literal integer anchor sample can be used with the rational
logarithm of the window node programs. -/
theorem anchor_log_against_rational (p A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF p A)
      (GaussianPositiveRationalLogarithm.sample p A one) (num 8) (unit p) := by
  have h := (log_sample_at p A).eqTrans (RationalGaussianEmbedding.embed_congr (harmonic_same_mesh A (mesh p) hA))
  exact distance_symmetric _ _ _ _ (unit_positive p) <|
    distance_congr (.eqRefl _) h.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianPositiveRationalLogarithmProperness.sample_interval_error p A one (.andI hA (le_refl one)))

#print axioms harmonic_same_mesh
#print axioms anchor_log_against_rational

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartLogBridge
