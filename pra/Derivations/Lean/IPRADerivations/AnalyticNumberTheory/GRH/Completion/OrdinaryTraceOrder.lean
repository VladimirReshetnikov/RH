import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicOrder

/-! # The ordinary trace order with quadratic discriminant −9239

Four squares give the dual frame in six rows. Tensoring with the
cyclotomic factor retains the imaginary unit and doubles the dimension.
No field hypothesis is needed for the metric estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open RationalMetricGraph (TraceOrder)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric)
open RationalDeterminantOrder (dual_bounds diagLe)
open RationalMatrixAlgebra (identityMat)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSymmetricFactorization (positivePivots)
open RationalMetricGraph.TraceOrder
open SpreadNeighborOrdinaryConductor (conductor)

variable {n : ℕ} {Γ : List (Fm PTm n)}


def quadratic : TraceOrder n :=
  RationalQuadratic.tables (num 2310) (num 9239) one (num 9) (num 21) (num 64)

theorem quadratic_valid : Γ ⊢[PRAAx] (quadratic : TraceOrder n).valid := by
  unfold quadratic
  apply RationalQuadratic.order
  · ipra_ring
  · ipra_ring
  · ipra_le 4619
  · exact num_le (a := 2) (b := 9239) (by decide)

def tables (a b : PTm n) := (OrdinaryCyclotomicOrder.tables a b).tensor quadratic

def unitColumn (a b : PTm n) :=
  (OrdinaryCyclotomicOrder.tables a b).extend quadratic (OrdinaryCyclotomicOrder.unitColumn a b)

theorem marked_tables (a b : PTm n) :
    Γ ⊢[PRAAx] (tables a b).marked (unitColumn a b) :=
  tensor_marked (OrdinaryCyclotomicOrder.marked_tables a b) quadratic_valid

theorem dimension (a b : PTm n) :
    Γ ⊢[PRAAx] (tables a b).dim ≐ two * phi (conductor (succ a) b) := by
  change Γ ⊢[PRAAx] (OrdinaryCyclotomicOrder.tables a b).dim * two ≐ _
  ipra_rw [OrdinaryCyclotomicOrder.dimension a b]
  ipra_ring

theorem order (a b : PTm n) :
    let A := tables a b
    let h := two * phi (conductor (succ a) b)
    Γ ⊢[PRAAx] RationalMetricGraph.boundedOrder A.E A.a A.C h A.frame A.rows A.scale ⋏
      RationalCoupled.imaginary A.E A.a A.C h (unitColumn a b) :=
  marked_at (marked_tables a b) (dimension a b)

theorem metric_bounds (a b : PTm n) :
    let A := tables a b
    let h := two * phi (conductor (succ a) b)
    let T := basisTraceGram A.E A.C h
    Γ ⊢[PRAAx] positivePivots T h ⋏ diagLe (ratInv T h) (identityMat h) h := by
  intro A h T
  have data := (order (Γ := Γ) a b).andE₁
  unfold RationalMetricGraph.boundedOrder at data
  ipra_rcases data as ⟨_,star,_,_,_,witness⟩
  exact dual_bounds (basisTraceGram_symmetric _ _ _ _ star) witness

theorem frame_rows (a b : PTm n) :
    Γ ⊢[PRAAx] (tables a b).rows ≐ num 3 * conductor (succ a) b := by
  change Γ ⊢[PRAAx] (OrdinaryCyclotomicOrder.tables a b).rows * (two+two+two) ≐ _
  ipra_rw [OrdinaryCyclotomicOrder.frame_rows a b,← OrdinaryCyclotomicOrder.scale a b]
  ipra_ring

theorem scale (a b : PTm n) :
    Γ ⊢[PRAAx] two * (tables a b).scale ≐ num 9239 * conductor (succ a) b := by
  change Γ ⊢[PRAAx] two * ((OrdinaryCyclotomicOrder.tables a b).scale * num 9239) ≐ _
  ipra_rw [← OrdinaryCyclotomicOrder.scale a b]
  ipra_ring

#print axioms metric_bounds
#print axioms frame_rows
#print axioms scale
#print axioms quadratic_valid
#print axioms dimension
#print axioms order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
