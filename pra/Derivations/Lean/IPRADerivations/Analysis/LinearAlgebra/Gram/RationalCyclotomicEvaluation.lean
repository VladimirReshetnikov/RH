import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBinaryOrbit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCyclotomicSum

/-! # Periods and evaluation rows of cyclotomic generators

The ordinary table uses a sum of powers at stride s. For the signed
shift the same argument uses the two terms at exponents zero and h. -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primitivePeriod)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalCyclicAction (power)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixValuation (actsLeft)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q w h s m : PTm n}

theorem cyclotomic_period (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m)
    (hh : Γ ⊢[PRAAx] lt one h) :
    Γ ⊢[PRAAx] matEq (power (entry (RationalCyclotomic.basis h s) one) h (s*succ m))
      (identityMat h) h h :=
  basis_period (cyclotomic_sum hs dim hh)

theorem cyclotomic_evaluation (hq : Γ ⊢[PRAAx] prime q)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*m)
    (hh : Γ ⊢[PRAAx] lt one h) (root : Γ ⊢[PRAAx] primitivePeriod q w (s*succ m)) :
    Γ ⊢[PRAAx] actsLeft q one (entry (RationalCyclotomic.basis h s) one)
      (evaluationRow w h) h one w :=
  basis_evaluation hq (RationalCyclotomic.basis_power hs dim) hs dim hh
    (cyclotomic_sum hs dim hh) root

theorem binary_period (hh : Γ ⊢[PRAAx] lt one h) :
    Γ ⊢[PRAAx] matEq (power (entry (RationalNegacyclic.basis h) one) h (h*two))
      (identityMat h) h h :=
  basis_period (m := one) (signed_orbit hh)

theorem binary_evaluation (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] lt one h) (root : Γ ⊢[PRAAx] primitivePeriod q w (h*two)) :
    Γ ⊢[PRAAx] actsLeft q one (entry (RationalNegacyclic.basis h) one)
      (evaluationRow w h) h one w :=
  basis_evaluation hq (RationalNegacyclic.basis_power h) (le_of_lt hh)
    (Common.mul_one_right h).eqSymm hh (signed_orbit hh) root

#print axioms cyclotomic_period
#print axioms cyclotomic_evaluation
#print axioms binary_period
#print axioms binary_evaluation

end LeanProofs.IPRA.Analysis.RationalMetricGraph
