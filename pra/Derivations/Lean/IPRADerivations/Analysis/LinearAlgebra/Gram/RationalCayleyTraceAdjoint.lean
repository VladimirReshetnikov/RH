import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCayleyPoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalBlockGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortGramBlock

/-! # Trace isometries from a map and its algebra adjoint

The regular trace adjoint preserves integrality even at a prime
dividing the discriminant. Its difference from the original map
is therefore an integral parameter for the Cayley transform. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_starAdjoint)
open RationalKroneckerProduct (symmetric_matKron)
open RationalLocalCayley (regular transform)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (integral_star_adjoint)
open RationalMetricTraceInequalities (adjoint_pair_flip)
open RationalPositiveDefiniteEquivalence (symmetric_identityMat)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram starAdjoint
  subst_starAdjoint blockMetric_mul_starAdjoint)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C U h M P Q : PTm n}

def traceSkew (E C U h M : PTm n) :=
  matSub M (starAdjoint (basisTraceGram E C h) M U U h) (U*h) (U*h)

ipra_subst traceSkew [subst_matSub,subst_starAdjoint,subst_basisTraceGram]

theorem integral_trace_adjoint (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a U U h M)
    (i : Γ ⊢[PRAAx] integralRect p M (U*h) (U*h)) :
    Γ ⊢[PRAAx] integralRect p (starAdjoint (basisTraceGram E C h) M U U h) (U*h) (U*h) := by
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,basis,ic,unit,d⟩
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  exact integral_star_adjoint hp basis hh unit ic star nz lin i

theorem trace_cayley_isometry (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a U U h M)
    (ok : Γ ⊢[PRAAx] regular p (traceSkew E C U h M) P Q (U*h)) :
    Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) U h
      (transform (traceSkew E C U h M) Q (U*h)) := by
  unfold traceBasis at b
  ipra_rcases b as ⟨_,star,_,_,_,d⟩
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have sym := symmetric_matKron (identityMat U) _ U h (symmetric_identityMat U) d.andE₁
  have ad := blockMetric_mul_starAdjoint _ M U U h nz
  exact cayley_isometry hp star.andE₁ lin (isBlockAlgMat_starAdjoint star nz lin)
    (matEq_symm ad) (matEq_symm (adjoint_pair_flip sym sym ad)) ok

#print axioms subst_traceSkew
#print axioms integral_trace_adjoint
#print axioms trace_cayley_isometry

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
