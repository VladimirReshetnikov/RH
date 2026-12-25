import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldPeriod
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrderStride
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseOrder
import IPRADerivations.Core.OrderTactics

/-! # Primitive actions of each order dividing the conductor

For N dividing P use multiplication by the (P/N)th power of the
generator. This action has order N. Each intermediate power minus
the identity is nonsingular over the rational base. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open Totient (phi)
open RationalCyclicAction (power subst_power order_stride field_nonfixed)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation (regular_power)
open RationalMetricGraph (TraceOrder regular_entry)
open RationalMetricGraph.TraceOrder (RowGenerator SplitField)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (inRegAlg stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N j : PTm n}
  {A : TraceOrder n} {G : RowGenerator n}

def primitiveAction (P N : PTm n) :=
  power (entry (baseTable P) one) (phi P) (quo P N)

ipra_subst primitiveAction [subst_power,subst_entry,subst_baseTable,phi,quo,subst_ap2]

theorem primitive_regular (N : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hd : Γ ⊢[PRAAx] lt one (phi P)) :
    Γ ⊢[PRAAx] inRegAlg (baseTable P) (stdCol (phi P) zero) (phi P) (primitiveAction P N) := by
  have alg := (cyclotomic_algebra hP).andE₁
  exact regular_power _ alg (regular_entry alg hd)

theorem primitive_order (j : PTm n) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G)
    (d : Γ ⊢[PRAAx] dvd N P) :
    Γ ⊢[PRAAx] Fm.iff (matEq (power (primitiveAction P N) (phi P) j)
      (identityMat (phi P)) (phi P) (phi P)) (dvd N j) := by
  have hP := (family two PhiLower.prime_two).positive
  have level := factor_of_dvd d
  have hs := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) level hP)
  exact order_stride hs level (base_order_of_family (j * quo P N) hd family)

theorem primitive_period (hd : Γ ⊢[PRAAx] lt one (phi P))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G)
    (d : Γ ⊢[PRAAx] dvd N P) :
    Γ ⊢[PRAAx] matEq (power (primitiveAction P N) (phi P) N)
      (identityMat (phi P)) (phi P) (phi P) :=
  (primitive_order N hd family d).iffMpr (dvd_refl N)

theorem primitive_nonfixed (hd : Γ ⊢[PRAAx] lt one (phi P))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q P A G)
    (d : Γ ⊢[PRAAx] dvd N P) (hj : Γ ⊢[PRAAx] le one j) (ltj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] nonzero (determinant (matSub (power (primitiveAction P N) (phi P) j)
      (identityMat (phi P)) (phi P) (phi P)) (phi P)) :=
  field_nonfixed (base_field_of_family family)
    (primitive_regular N (family two PhiLower.prime_two).positive hd)
    (primitive_order j hd family d) hj ltj

#print axioms subst_primitiveAction
#print axioms primitive_regular
#print axioms primitive_order
#print axioms primitive_period
#print axioms primitive_nonfixed

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
