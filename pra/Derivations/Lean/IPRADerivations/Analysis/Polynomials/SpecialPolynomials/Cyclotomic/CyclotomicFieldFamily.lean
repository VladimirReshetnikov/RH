import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseTrace
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRootReadings
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.SplittingPrime
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # Transfer from a uniform family of split fields

The dimension-one case needs no choice of generator. In larger
dimension the comparison prime is selected only after the trace
order and its starting column have been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Totient (phi)
open ModularArithmetic.Jacobi (relationHeight)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (RowGenerator SplitField)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q h : PTm n}
  {A : TraceOrder n} {G : RowGenerator n}

theorem base_field_at_prime (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (nd : Γ ⊢[PRAAx] neg (dvd q P))
    (f : SplitField Γ q P A G)
    (large : Γ ⊢[PRAAx] lt (relationHeight G.T G.X (lastPower P) (phi P)) q) :
    Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P) := by
  have hP := f.positive
  ipra_rcases lt_or_le one (phi P) as hd | small with [hP,hq,hh,level,nd,large]
  · have g := f.generator
    refine base_field_of_trace hq hh level hd (A := A) (G := G) ?_ large
      (lastPower_readings hq hh level nd hd)
    exact ⟨⟨g.valid.wk,g.regular.wk,g.integer.wk,g.period.wk,g.column.wk,g.rows.wk⟩,
      f.field.wk,hP,f.degree.wk,f.unit.wk,f.entries.wk⟩
  exact base_field_one hP (le_antisymm small (AnalyticNumberTheory.Order.phi_positive hP))

theorem base_field_of_family
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G) :
    Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P) := by
  have hP := (family two PhiLower.prime_two).positive
  have sel := Ramanujan.PowerTest.splitting_prime
    (relationHeight G.T G.X (lastPower P) (phi P)) hP
  ipra_rcases sel as ⟨hq,large,hh,level,nd⟩
  exact base_field_at_prime hq hh level nd (family _ hq) large

#print axioms base_field_at_prime
#print axioms base_field_of_family

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
