import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitField
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiKrylovReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitTable

/-! # Comparing the power table with a split trace order

The comparison uses only a trace order of the right degree at a single
prime. The bound on the prime uses the generator and starting column,
so they can be fixed before the splitting prime is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixValuation (primitiveRows subst_primitiveRows)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (SplitField RowGenerator)
open RationalStarAlgebraTraceForm (stdCol subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h P : PTm n}
  {A : TraceOrder n} {G : RowGenerator n}

theorem base_field_of_trace (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (f : SplitField Γ q P A G)
    (large : Γ ⊢[PRAAx] lt (relationHeight G.T G.X (lastPower P) (phi P)) q)
    (readings : Γ ⊢[PRAAx] wrapReadings q h P (lastPower P) (phi P)) :
    Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P) := by
  have rows : Γ ⊢[PRAAx] primitiveRows G.F q P G.T G.X (phi P) G.z := by
    ipra_rw [← f.degree] using [subst_primitiveRows]
    exact f.generator.rows
  have it : Γ ⊢[PRAAx] integerRect G.T (phi P) (phi P) := by
    ipra_rw [← f.degree] using [subst_integerRect]
    exact f.generator.integer
  have ix : Γ ⊢[PRAAx] integralRect q G.X (phi P) one := by
    ipra_rw [← f.degree] using [subst_integralRect]
    exact f.generator.column
  have split := splitTable_spec hq hh level rows
  have iw := integral_of_integer hq (lastPower_integer f.positive hd)
  have agree := wrap_agreement hq (integral_of_integer hq it) ix split.andE₁ split.andE₂ iw readings
  refine base_field_of_split (F := A.E) (a := A.a) f.positive hd hq hh level ?_ ?_
    it ix split.andE₁ split.andE₂ large agree
  · ipra_rw [← f.degree] using [subst_isRatField]
    exact f.field
  · ipra_rw [← f.degree] using [subst_inRegAlg]
    exact f.generator.regular

#print axioms base_field_of_trace

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
