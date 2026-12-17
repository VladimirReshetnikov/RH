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
/-- Adjoin each prime-power part to the factors of coprime conductor. -/
def tail11 : TraceOrder n := (cyclotomic (num 11) (num 10) one).tensor quadratic

def tail7 : TraceOrder n := (cyclotomic (num 7) (num 6) one).tensor tail11

def tail5 : TraceOrder n := (cyclotomic (num 5) (num 4) one).tensor tail7

def tail3 (b : PTm n) := (cyclotomic (num 3) (num 2) (pw (num 3) b)).tensor tail5

def tables (a b : PTm n) := (binary a).tensor (tail3 b)

def unitColumn (a b : PTm n) := (binary a).extend (tail3 b) (binaryUnit a)

theorem tail11_valid : Γ ⊢[PRAAx] (tail11 : TraceOrder n).valid :=
  tensor_valid (cyclotomic_num 10 (by decide) (le_refl one)) quadratic_valid

theorem tail7_valid : Γ ⊢[PRAAx] (tail7 : TraceOrder n).valid :=
  tensor_valid (cyclotomic_num 6 (by decide) (le_refl one)) tail11_valid

theorem tail5_valid : Γ ⊢[PRAAx] (tail5 : TraceOrder n).valid :=
  tensor_valid (cyclotomic_num 4 (by decide) (le_refl one)) tail7_valid

theorem ternary_valid (b : PTm n) :
    Γ ⊢[PRAAx] (cyclotomic (num 3) (num 2) (pw (num 3) b)).valid :=
  cyclotomic_num 2 (by decide) (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b)

theorem tail3_valid (b : PTm n) : Γ ⊢[PRAAx] (tail3 b).valid :=
  tensor_valid (ternary_valid b) tail5_valid

theorem marked_tables (a b : PTm n) :
    Γ ⊢[PRAAx] (tables a b).marked (unitColumn a b) :=
  tensor_marked (binary_marked a) (tail3_valid b)

theorem dimension (a b : PTm n) :
    Γ ⊢[PRAAx] (tables a b).dim ≐ two * phi (conductor (succ a) b) := by
  change Γ ⊢[PRAAx] pw (num 2) (succ a) * (num 2 * pw (num 3) b *
    (num 4 * one * (num 6 * one * (num 10 * one * two)))) ≐ _
  ipra_rw [SpreadNeighborOrdinaryConductor.conductor_totient (succ a) b]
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
  change Γ ⊢[PRAAx] pw (num 2) (succ a) * ((num 2+one) * pw (num 3) b *
    ((num 4+one) * one * ((num 6+one) * one * ((num 10+one) * one * (two+two+two))))) ≐ _
  unfold conductor SpreadNeighborOrdinaryConductor.odd
  ipra_rw [pw_succ (num 2) (succ a),pw_succ (num 3) b]
  ipra_ring

theorem scale (a b : PTm n) :
    Γ ⊢[PRAAx] two * (tables a b).scale ≐ num 9239 * conductor (succ a) b := by
  unfold conductor SpreadNeighborOrdinaryConductor.odd
  change Γ ⊢[PRAAx] two * (pw (num 2) (succ a) * (num 3 * pw (num 3) b *
    (num 5 * one * (num 7 * one * (num 11 * one * num 9239))))) ≐ _
  ipra_rw [pw_succ (num 2) (succ a),pw_succ (num 3) b]
  ipra_ring

#print axioms metric_bounds
#print axioms frame_rows
#print axioms scale
#print axioms quadratic_valid
#print axioms dimension
#print axioms order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
