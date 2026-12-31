import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnitAdjoints
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitCayley

/-! # A regular Cayley parameter supported away from its adjoint

Suppose M and M† have zero product modulo p. Correct the two
inverses for M−M† and take its Cayley transform. This gives an
exact isometry which is integral at p. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalLocalCayley (regular transform plusInverse minusInverse regular_transform
  subst_transform subst_plusInverse subst_minusInverse difference_regular)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram starAdjoint subst_starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C U h M P Q : PTm n}

def tracePlus (p E C U h M P Q : PTm n) :=
  let D := starAdjoint (basisTraceGram E C h) Q U U h
  plusInverse p (traceSkew E C U h M) P D (U*h)

def traceMinus (p E C U h M P Q : PTm n) :=
  let D := starAdjoint (basisTraceGram E C h) P U U h
  minusInverse p (traceSkew E C U h M) Q D (U*h)

def traceFactor (p E C U h M P Q : PTm n) :=
  transform (traceSkew E C U h M) (traceMinus p E C U h M P Q) (U*h)

ipra_subst tracePlus [subst_plusInverse,subst_traceSkew,subst_starAdjoint,subst_basisTraceGram]
ipra_subst traceMinus [subst_minusInverse,subst_traceSkew,subst_starAdjoint,subst_basisTraceGram]
ipra_subst traceFactor [subst_transform,subst_traceSkew,subst_traceMinus]

theorem trace_skew_regular (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a U U h M)
    (ok : Γ ⊢[PRAAx] regular p M P Q (U*h))
    (orth : let d := U*h
            let N := starAdjoint (basisTraceGram E C h) M U U h
            Γ ⊢[PRAAx] modAt p one (matMul M N d d d) (zeroMat d d) d d) :
    Γ ⊢[PRAAx] regular p (traceSkew E C U h M) (tracePlus p E C U h M P Q)
      (traceMinus p E C U h M P Q) (U*h) :=
  (difference_regular hp ok (trace_adjoint_regular hp b lin ok) orth).andE₁

theorem trace_factor (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a U U h M)
    (ok : Γ ⊢[PRAAx] regular p M P Q (U*h))
    (orth : let d := U*h
            let N := starAdjoint (basisTraceGram E C h) M U U h
            Γ ⊢[PRAAx] modAt p one (matMul M N d d d) (zeroMat d d) d d) :
    let A := traceFactor p E C U h M P Q
    Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) U h A ⋏ integralRect p A (U*h) (U*h) := by
  have r := trace_skew_regular hp b lin ok orth
  exact .andI (trace_cayley_isometry hp b lin r) (regular_transform hp r).andE₁

#print axioms subst_tracePlus
#print axioms subst_traceMinus
#print axioms subst_traceFactor
#print axioms trace_skew_regular
#print axioms trace_factor

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
