import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasePeriod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitOrder

/-! # Exact order of the computed cyclotomic generator

Transport supplies the period P and a normalized row at any splitting
prime. The row at one detects every return of the computed generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open Totient (phi)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integral_of_integer integer_identity)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (RowGenerator SplitField)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n} {A : TraceOrder n} {G : RowGenerator n}

theorem base_order_all (hd : Γ ⊢[PRAAx] lt one (phi P))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G) :
    let m := Syn.shift (phi P)
    Γ ⊢[PRAAx] Fm.all (Fm.iff (matEq (power (Syn.shift (entry (baseTable P) one)) m (var 0))
      (identityMat m) m m) (dvd (Syn.shift P) (var 0))) := by
  have hP := (family two PhiLower.prime_two).positive
  have sel := Ramanujan.PowerTest.splitting_prime zero hP
  ipra_rcases sel as ⟨hq,_large,hh,level,_nd⟩
  have rows := base_rows_of_transport hq hh level (family _ hq) (base_transport_of_family hd family)
  have z : Γ ⊢[PRAAx] lt zero (phi P) := le_trans Common.one_le_two hd
  exact ModularArithmetic.Jacobi.split_order_all hq hh level (le_trans hd (Totient.phi_le_self P))
    (integral_of_integer hq (base_generator_integer hP hd))
    (integral_of_integer hq (integer_column (integer_identity _) z))
    rows.andE₁ rows.andE₂ (base_period_of_family hd family)

theorem base_order_of_family (j : PTm n) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G) :
    Γ ⊢[PRAAx] Fm.iff (matEq (power (entry (baseTable P) one) (phi P) j)
      (identityMat (phi P)) (phi P) (phi P)) (dvd P j) := by
  have ord := base_order_all hd family
  ipra_elim ord at j using [Fm.iff,RationalMatrixAlgebra.subst_matEq,
    RationalCyclicAction.subst_power,RationalMatrixAlgebra.subst_identityMat,dvd,rem,subst_ap2]

#print axioms base_order_all
#print axioms base_order_of_family

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
