import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceLevel

/-! # The common trace metric for the ordinary frame lists -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra
open LeanProofs.IPRA.Analysis
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMetricGraph (bounded_order_metric)
open RationalMetricGraph.TraceOrder (marked_at)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open FinalLevelPlaceCount (fullCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def levelMetric (x : PTm n) :=
  let A := levelTables x
  basisTraceGram A.E A.C (two * fullCount (num 18480) x)

theorem level_metric (x : PTm n) :
    let h := two * fullCount (num 18480) x
    let T := levelMetric x
    Γ ⊢[PRAAx] symmetric T h ⋏ positivePivots T h ⋏ integerMatrix T h := by
  have ord := marked_at (marked_tables (Γ := Γ) (binaryIndex x) (ternaryIndex x)) (level_dimension x)
  exact bounded_order_metric ord.andE₁

#print axioms level_metric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
