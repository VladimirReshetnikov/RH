import IPRADerivations.Foundations.ExactSquare
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorDiscriminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceMetric

/-! # The exact square root of the ordinary trace discriminant -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ExactSquare (exact_square)
open RationalMetricGraph.TraceOrder
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (subst_basisTraceGram)
open FinalLevelPlaceCount (fullCount)
open PairedDiscriminants (magnitude subst_magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_disc (a b : PTm n) :
    let D := (tables a b).disc
    Γ ⊢[PRAAx] pw (isqrt D) two ≐ D := by
  have even₂ : Γ ⊢[PRAAx] (binary a).dim ≐ two * pw two a :=
    (pw_succ two a).eqTrans (mul_comm _ _)
  have even₃ : Γ ⊢[PRAAx] (tail3 b).dim ≐ two * (pw (num 3) b * tail5.dim) :=
    mul_assoc _ _ _
  exact exact_square (tensor_disc_square (binary_marked a).andE₁ (tail3_valid b) even₂ even₃)

theorem level_square (x : PTm n) :
    let D := magnitude (determinant (levelMetric x) (two * fullCount (num 18480) x))
    Γ ⊢[PRAAx] pw (isqrt D) two ≐ D := by
  have sq : Γ ⊢[PRAAx] pw (isqrt (levelTables x).disc) two ≐ (levelTables x).disc :=
    square_disc _ _
  unfold disc at sq
  ipra_rw [level_dimension x] at sq using [subst_magnitude,subst_determinant,subst_basisTraceGram]
  exact sq

#print axioms square_disc
#print axioms level_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
