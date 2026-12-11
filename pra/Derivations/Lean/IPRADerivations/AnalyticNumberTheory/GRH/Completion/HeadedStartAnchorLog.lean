import IPRADerivations.Analysis.Gamma.EulerProducts.Approximants.GaussianGammaFiniteApproximantName
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-! The original harmonic logarithm at the positive integer anchor.
The actual samples are nonnegative real and bounded by the anchor minus one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartAnchorLog

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (quo_anti)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open GammaEulerConstantName (mesh mesh_positive)
open GammaEulerMesh (factorial_positive)
open GammaMeshRobinLogBridge (count harmonicLog harmonic_value leftSum rightSum rectangle_balance terminal_left_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_bounded radius_represents)
open GaussianGammaFiniteApproximantName (logF log_sample_at)
open GaussianPositiveRealArithmetic (positive positive_from_representation positive_congr)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (p A : PTm n) : PTm n := ap2 logF p A

ipra_subst sample

private def numerator (A Q : PTm n) : PTm n := rightSum Q (count A Q) (fact (Q*A))

private theorem numerator_le (A Q : PTm n) (hA : Γ ⊢[PRAAx] le one A)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx] le (numerator A Q) (pred A*fact (Q*A)) := by
  let T := count A Q
  let F := fact (Q*A)
  have balance := rectangle_balance Q T F hQ
  have h := quo_anti (pos_of_one_le hQ) (le_add_right Q T) (F := F)
  have side : Γ ⊢[PRAAx] le (rightSum Q T F+quo F Q) (leftSum Q T F+quo F Q) :=
    le_congr balance.eqSymm (.eqRefl _) (add_le_add_left (leftSum Q T F) h)
  have leLeft := LeanProofs.IPRA.le_of_add_le_add_right side
  exact le_trans leLeft (terminal_left_bound A Q hA hQ)

private theorem read_at (p A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] sample p A ≐ radiusPoint (numerator A (mesh p)) (fact (mesh p*A)) := by
  let Q := mesh p
  let F := fact (Q*A)
  let N := numerator A Q
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive _
  have hrep := embed_from_representation _ _ _ (harmonic_value (Γ := Γ) A Q hA)
  exact (log_sample_at p A).eqTrans (canonical_unique _ _ (radiusNumerator N) F
    (embed_canonical _) (ofGaussian_canonical _ _ hF) hF hrep (radius_represents N F hF))

theorem sample_bounded (p A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] bounded (sample p A) (pred A) one := by
  let Q := mesh p
  let F := fact (Q*A)
  let N := numerator A Q
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive _
  exact bound_congr (read_at p A hA).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hF (le_refl one)
      (le_congr (by ipra_ring) (by ipra_ring) (numerator_le A Q hA (mesh_positive p)))
      (radius_bounded N F hF))

theorem sample_positive (p A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] positive (sample p A) := by
  let Q := mesh p
  let F := fact (Q*A)
  let N := numerator A Q
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive _
  exact positive_congr (read_at p A hA).eqSymm <|
    positive_from_representation _ N F (ofGaussian_canonical _ _ hF) hF (radius_represents N F hF)

#print axioms sample_bounded
#print axioms sample_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartAnchorLog
