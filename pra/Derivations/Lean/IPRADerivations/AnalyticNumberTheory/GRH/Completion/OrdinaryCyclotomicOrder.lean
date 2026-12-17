import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

/-! # The integral trace order for the ordinary cyclotomic conductor

The two parameters a,b give conductor 2^(a+2) · 3^(b+1) · 5 · 7 · 11.
The binary factor supplies the imaginary unit. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryCyclotomicOrder

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder
open SpreadNeighborOrdinaryConductor (conductor conductor_totient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def oddPart (b : PTm n) : TraceOrder n :=
  (cyclotomic (num 3) (num 2) (pw (num 3) b)).tensor
    ((cyclotomic (num 5) (num 4) one).tensor
      ((cyclotomic (num 7) (num 6) one).tensor (cyclotomic (num 11) (num 10) one)))

def tables (a b : PTm n) := (binary a).tensor (oddPart b)

def unitColumn (a b : PTm n) := (binary a).extend (oddPart b) (binaryUnit a)

theorem odd_valid (b : PTm n) : Γ ⊢[PRAAx] (oddPart b).valid :=
  tensor_valid (cyclotomic_num 2 (by decide) (pw_one_le (num_le (a := 1) (b := 3) (by decide)) b))
    (tensor_valid (cyclotomic_num 4 (by decide) (le_refl one))
      (tensor_valid (cyclotomic_num 6 (by decide) (le_refl one))
        (cyclotomic_num 10 (by decide) (le_refl one))))

theorem marked_tables (a b : PTm n) :
    Γ ⊢[PRAAx] (tables a b).marked (unitColumn a b) :=
  tensor_marked (binary_marked a) (odd_valid b)

theorem dimension (a b : PTm n) :
    Γ ⊢[PRAAx] (tables a b).dim ≐ phi (conductor (succ a) b) := by
  refine Prf.eqTrans ?_ (conductor_totient (succ a) b).eqSymm
  change Γ ⊢[PRAAx] pw (num 2) (succ a) * (num 2 * pw (num 3) b *
    (num 4 * one * (num 6 * one * (num 10 * one)))) ≐ _
  ipra_ring

theorem scale (a b : PTm n) :
    Γ ⊢[PRAAx] two * (tables a b).scale ≐ conductor (succ a) b := by
  unfold conductor SpreadNeighborOrdinaryConductor.odd
  change Γ ⊢[PRAAx] num 2 * (pw (num 2) (succ a) * (num 3 * pw (num 3) b *
    (num 5 * one * (num 7 * one * (num 11 * one))))) ≐ _
  ipra_rw [pw_succ (num 2) (succ a),pw_succ (num 3) b]
  ipra_ring

theorem frame_rows (a b : PTm n) :
    Γ ⊢[PRAAx] (tables a b).rows ≐ (tables a b).scale := by
  change Γ ⊢[PRAAx] pw two (succ a) * ((num 2+one) * pw (num 3) b *
    ((num 4+one) * one * ((num 6+one) * one * ((num 10+one) * one)))) ≐
    pw two (succ a) * (num 3 * pw (num 3) b * (num 5 * one * (num 7 * one * (num 11 * one))))
  ipra_ring

#print axioms marked_tables
#print axioms dimension
#print axioms scale
#print axioms frame_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryCyclotomicOrder
