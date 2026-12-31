import IPRADerivations.Algebra.QuadraticCoprime
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormProjector
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticTraceFactor

/-! # Scalar trace and its inverse along a tower of norm factors

The sum of the two actions remains a scalar under extension. For
a negative discriminant coprime to a product of two distinct primes,
the same signed integer inverts the trace at both primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.QuadraticCoprime (coeffRe coeffIm inverse_negative)
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (trace inverse squareInv squareError square_inverse)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SignedBezout (u v)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNormRows (quadratic_trace repeat_trace trace_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMetricGraph.TraceFactor

def scalarTrace (P : TraceFactor n) (s : PTm n) :=
  let h := P.base.dim
  matEq (matAdd P.action P.bar h h) (scaleMat s (identityMat h) h h) h h

theorem quadratic_scalar (c d : PTm n) (π : QT n) :
    Γ ⊢[PRAAx] (quadraticFactor c d π).scalarTrace (normalize (trace (ZT.ofNat one) π) one) :=
  quadratic_trace (-ZT.ofNat c) (ZT.ofNat one) π

theorem extend_scalar (A : TraceOrder n) {P : TraceFactor n} {s : PTm n}
    (tr : Γ ⊢[PRAAx] P.scalarTrace s) : Γ ⊢[PRAAx] (extend A P).scalarTrace s :=
  repeat_trace A.dim tr

theorem scalar_at {P : TraceFactor n} {s h : PTm n} (tr : Γ ⊢[PRAAx] P.scalarTrace s)
    (e : Γ ⊢[PRAAx] P.base.dim ≐ h) :
    Γ ⊢[PRAAx] matEq (matAdd P.action P.bar h h) (scaleMat s (identityMat h) h h) h h := by
  ipra_rw [← e] using [subst_matEq,subst_matAdd,subst_scaleMat,subst_identityMat]
  exact tr

end RationalMetricGraph.TraceFactor

namespace RationalNormRows

def traceUnit (a b : ZT n) (π : QT n) (d k : PTm n) :=
  π.im * squareInv a b π k (coeffRe π.re π.im) (coeffIm π.re π.im)
    (-(u d (ZT.ofNat k))) (-(v d (ZT.ofNat k)))

def traceError (a b : ZT n) (π : QT n) (d k : PTm n) :=
  ZT.ofNat k * squareError a b π (coeffRe π.re π.im) (coeffIm π.re π.im)
    (-(u d (ZT.ofNat k))) (-(v d (ZT.ofNat k)))

theorem trace_unit {a b : ZT n} {π : QT n} {p q d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (lt : Γ ⊢[PRAAx] lt p q)
    (hn : Γ ⊢[PRAAx] ZT.eq (HermitianForms.norm a b π) (ZT.ofNat (p*q)))
    (hd : Γ ⊢[PRAAx] ZT.eq (TraceForm.disc a b) (-ZT.ofNat d))
    (hc : Γ ⊢[PRAAx] gcd d (p*q) ≐ one) :
    Γ ⊢[PRAAx] inverse (trace b π) (p*q) (traceUnit a b π d (p*q)) (traceError a b π d (p*q)) :=
  trace_inverse a b π (square_inverse a b π _ _ _ _ _ hn (QuadraticCoprime.bezout a b π p q hp hq lt hn)
    (inverse_negative _ _ _ hd hc))

end RationalNormRows

#print axioms RationalMetricGraph.TraceFactor.quadratic_scalar
#print axioms RationalMetricGraph.TraceFactor.extend_scalar
#print axioms RationalMetricGraph.TraceFactor.scalar_at
#print axioms RationalNormRows.trace_unit

end LeanProofs.IPRA.Analysis
