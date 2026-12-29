import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerEvaluationLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGeneratorTransport
import IPRADerivations.Core.InductTactics

/-! # Simultaneous eigenrows from a power basis

The i-th regular matrix is the i-th power of the generator. Thus a single
left eigenrow congruence supplies all basis values, witnessed by powers
of the generator value. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primitivePeriod teichmullerPower)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power orbitSum)
open RationalMatrixAlgebra
open RationalMatrixValuation (actsLeft subst_actsLeft actsLeft_power actsLeft_congr)
open RationalMetricGraph (powerBasis subst_powerBasis evaluationRow basis_evaluation_of_sum
  basis_evaluation_lifted)
open RationalRegularTransport (entry_power)
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E h L a w s b : PTm n}

theorem basisEigenrow_of_generator (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isRatAlg E (stdCol h zero) h) (basis : Γ ⊢[PRAAx] powerBasis E h)
    (hh : Γ ⊢[PRAAx] lt one h) (ig : Γ ⊢[PRAAx] integralRect p (entry E one) h h)
    (act : Γ ⊢[PRAAx] actsLeft p k (entry E one) L h one a) :
    Γ ⊢[PRAAx] basisEigenrow p k E h L := by
  unfold basisEigenrow
  ipra_enter [hi] with [hp,alg,basis,hh,ig,act] using [subst_prime,subst_isRatAlg,subst_stdCol,
    subst_powerBasis,subst_integralRect,subst_entry,subst_actsLeft,subst_hasLeftValue]
  ipra_scope i sh Δ
  unfold hasLeftValue
  ipra_witness (pw (sh a) i) using [subst_actsLeft]
  exact actsLeft_congr hp (matEq_symm (entry_power alg basis hh hi)) (.eqRefl _)
    (actsLeft_power i hp ig act)

theorem basisEigenrow_of_sum (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isRatAlg E (stdCol h zero) h) (basis : Γ ⊢[PRAAx] powerBasis E h)
    (hh : Γ ⊢[PRAAx] lt one h) (ig : Γ ⊢[PRAAx] integralRect p (entry E one) h h)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*b)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power (entry E one) h s) h (succ b)) (zeroMat h h) h h)
    (sum : Γ ⊢[PRAAx] dvd (pw p k) (gd one (pw w s) (succ b))) :
    Γ ⊢[PRAAx] basisEigenrow p k E h (evaluationRow w h) :=
  basisEigenrow_of_generator hp alg basis hh ig (basis_evaluation_of_sum hp basis hs dim vanish sum)

theorem basisEigenrow_of_root (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isRatAlg E (stdCol h zero) h) (basis : Γ ⊢[PRAAx] powerBasis E h)
    (hh : Γ ⊢[PRAAx] lt one h) (ig : Γ ⊢[PRAAx] integralRect p (entry E one) h h)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*b)
    (vanish : Γ ⊢[PRAAx] matEq (orbitSum (power (entry E one) h s) h (succ b)) (zeroMat h h) h h)
    (root : Γ ⊢[PRAAx] primitivePeriod p w (s*succ b)) :
    Γ ⊢[PRAAx] basisEigenrow p k E h (evaluationRow (teichmullerPower p k w) h) :=
  basisEigenrow_of_generator hp alg basis hh ig (basis_evaluation_lifted k hp basis hs dim hh vanish root)

#print axioms basisEigenrow_of_generator
#print axioms basisEigenrow_of_sum
#print axioms basisEigenrow_of_root

end LeanProofs.IPRA.Analysis.RationalSplitColumn
