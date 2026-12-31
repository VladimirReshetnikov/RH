import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportPeriod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFieldFamily

/-! # Period of the computed cyclotomic generator

One large splitting prime supplies an exact change of rational basis.
The period follows from that of the trace order. The change of basis
then transports normalized rows at every splitting prime, independently
of the size of that prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open Totient (phi)
open ModularArithmetic.Jacobi (relationHeight splitRows normalized splitTable transport_rows)
open RationalCyclicAction (power subst_power)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralRepresentation (period_of_intertwining)
open RationalKrylovMatrix (krylov krylov_integral krylov_zero)
open RationalMatrixAlgebra (matEq matEq_symm matMul identityMat subst_identityMat subst_matEq)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (RowGenerator SplitField SplitGenerator)
open RationalRegularTransport (powerTransport powerTransport_of_generator)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q h T X : PTm n}
  {A : TraceOrder n} {G : RowGenerator n}

/-- The same generator at each prime gives a fixed change of basis. -/
theorem base_transport_of_generators (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (degree : Γ ⊢[PRAAx] A.dim ≐ phi P)
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitGenerator Γ q P A G) :
    Γ ⊢[PRAAx] baseTransport P G.T G.X := by
  have sel := Ramanujan.PowerTest.splitting_prime
    (relationHeight G.T G.X (lastPower P) (phi P)) hP
  ipra_rcases sel as ⟨hq,large,hh,level,nd⟩
  exact base_transport_of_generator hq hh level hP hd degree (family _ hq) large
    (lastPower_readings hq hh level nd hd)

theorem base_transport_of_family (hd : Γ ⊢[PRAAx] lt one (phi P))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G) :
    Γ ⊢[PRAAx] baseTransport P G.T G.X := by
  have f := family two PhiLower.prime_two
  exact base_transport_of_generators f.positive hd f.degree (fun q hq => (family q hq).generator)

theorem base_power_transport (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (tr : Γ ⊢[PRAAx] baseTransport P T X) :
    Γ ⊢[PRAAx] powerTransport (baseTable P) (krylov T X (phi P)) T (phi P) :=
  powerTransport_of_generator (cyclotomic_algebra hP).andE₁ (base_power hP) hd tr.andE₂

theorem base_period_of_transport (tr : Γ ⊢[PRAAx] baseTransport P T X)
    (period : Γ ⊢[PRAAx] matEq (power T (phi P) P) (identityMat (phi P)) (phi P) (phi P)) :
    Γ ⊢[PRAAx] matEq (power (entry (baseTable P) one) (phi P) P)
      (identityMat (phi P)) (phi P) (phi P) :=
  period_of_intertwining tr.andE₁ (matEq_symm tr.andE₂) period

theorem base_period_of_generators (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (degree : Γ ⊢[PRAAx] A.dim ≐ phi P)
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitGenerator Γ q P A G) :
    Γ ⊢[PRAAx] matEq (power (entry (baseTable P) one) (phi P) P)
      (identityMat (phi P)) (phi P) (phi P) := by
  apply base_period_of_transport (base_transport_of_generators hP hd degree family)
  ipra_rw [← degree] using [subst_matEq,subst_power,subst_identityMat]
  exact (family two PhiLower.prime_two).period

theorem base_period_of_family (hd : Γ ⊢[PRAAx] lt one (phi P))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G) :
    Γ ⊢[PRAAx] matEq (power (entry (baseTable P) one) (phi P) P)
      (identityMat (phi P)) (phi P) (phi P) := by
  have f := family two PhiLower.prime_two
  exact base_period_of_generators f.positive hd f.degree (fun q hq => (family q hq).generator)

/-- The new prime need not exceed the height used to establish transport. -/
theorem base_rows_of_generator (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (hP : Γ ⊢[PRAAx] le one P)
    (degree : Γ ⊢[PRAAx] A.dim ≐ phi P) (g : SplitGenerator Γ q P A G)
    (tr : Γ ⊢[PRAAx] baseTransport P G.T G.X) :
    let d := phi P
    let H := splitTable G.F q h P d G.z
    let R := matMul H (krylov G.T G.X d) P d d
    Γ ⊢[PRAAx] splitRows q h P (entry (baseTable P) one) d R ⋏
      normalized q P R (stdCol d zero) d := by
  ipra_rcases trace_rows_of_generator hq hh level degree g as ⟨it,ix,rows,norm⟩
  have ij := krylov_integral hq (integral_of_integer hq it) ix
  exact transport_rows hq ij tr.andE₂
    (krylov_zero G.T G.X (AnalyticNumberTheory.Order.phi_positive hP)) rows norm

theorem base_rows_of_transport (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*P) (f : SplitField Γ q P A G)
    (tr : Γ ⊢[PRAAx] baseTransport P G.T G.X) :
    let d := phi P
    let H := splitTable G.F q h P d G.z
    let R := matMul H (krylov G.T G.X d) P d d
    Γ ⊢[PRAAx] splitRows q h P (entry (baseTable P) one) d R ⋏
      normalized q P R (stdCol d zero) d :=
  base_rows_of_generator hq hh level f.positive f.degree f.generator tr

#print axioms base_transport_of_generators
#print axioms base_transport_of_family
#print axioms base_power_transport
#print axioms base_period_of_transport
#print axioms base_period_of_generators
#print axioms base_period_of_family
#print axioms base_rows_of_generator
#print axioms base_rows_of_transport

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
